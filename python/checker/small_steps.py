"""Replay the small-index Berry--Esseen proof. Only Python's standard library is needed."""
from dataclasses import dataclass
from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import factorial, isqrt
from pathlib import Path
import argparse
import csv
import io
import json
import zipfile
from concurrent.futures import ProcessPoolExecutor
from contextlib import nullcontext

Q = Fraction
UNIT = 800_000          # denominator for CDF bounds and cubic coefficients
MOMENT_UNIT = 10_000    # denominator for endpoints in (gamma,rho)
R = 4                   # polynomial rays start at -4 and 4

def require(condition, reason):
    if not condition:
        raise ValueError(reason)

def ceil_div(a, b):
    return -((-a) // b)

def target(m):
    """Lower rational value of the allowed raw discrepancy divided by rho."""
    if m == 2:
        return Q(2, 7)
    if m == 3:
        return Q(59, 250)
    scale = 10**12
    return Q(isqrt((4097*scale)**2 // (10000**2*m)), scale)

def density_at_zero():
    def atan_interval(x):
        upper = sum((-1)**k*x**(2*k+1)/(2*k+1) for k in range(13))
        return upper-x**27/27, upper
    a, b = atan_interval(Q(1,5)), atan_interval(Q(1,239))
    # Machin's identity: pi=16 atan(1/5)-4 atan(1/239).
    pi_low, pi_high = 16*a[0]-4*b[1], 16*a[1]-4*b[0]
    low, high = Q(39894228040,10**11), Q(39894228041,10**11)
    require(2*pi_high*low**2 < 1 < 2*pi_low*high**2, "Gaussian density enclosure")
    return low, high

PHI_LOW, PHI_HIGH = density_at_zero()

@lru_cache(maxsize=None)
def normal_lower(m, h):
    """Round down Phi(h/sqrt(m)) at a rational raw threshold."""
    scale = 10**12
    root = isqrt(m*scale**2)
    x = h*scale/(root+(h >= 0))
    y = abs(x)
    terms = 25 if x < 0 else 24
    integral = sum((-1)**k*y**(2*k+1)/(2**k*factorial(k)*(2*k+1)) for k in range(terms))
    require(integral >= 0, "Gaussian integral enclosure on its stated domain")
    lower = Q(1,2)+(PHI_LOW if x >= 0 else -PHI_HIGH)*integral
    return Q(lower.numerator*10**10//lower.denominator,10**10)

@dataclass(frozen=True)
class MomentBox:
    gamma_low: int
    gamma_high: int
    rho_low: int
    rho_high: int

    def __post_init__(self):
        endpoints = (self.gamma_low, self.gamma_high, self.rho_low, self.rho_high)
        require(all(type(x) is int for x in endpoints),
                "moment endpoints must be integers in units of 1/10000")

    def expectation(self, slopes):
        """Upper expectation of the four nonconstant terms, times MOMENT_UNIT."""
        _, quadratic, skew, absolute = slopes
        return (quadratic*MOMENT_UNIT
                + skew*(self.gamma_high if skew>=0 else self.gamma_low)
                + absolute*(self.rho_high if absolute>=0 else self.rho_low))

    def contains(self, a, b, c, d):
        return self.gamma_low<=a<=b<=self.gamma_high and self.rho_low<=c<=d<=self.rho_high

def check_partition(boxes, cap, min_rho=MOMENT_UNIT):
    """Cover the closed band min_rho / MOMENT_UNIT <= rho <= cap."""
    level = cap*MOMENT_UNIT
    require(MOMENT_UNIT <= min_rho < level, "invalid moment band")
    require(all(-level<=b.gamma_low<b.gamma_high<=level
                and MOMENT_UNIT<=b.rho_low<b.rho_high<=level for b in boxes), "invalid parameter box")
    gs = sorted({-level,level,*(x for b in boxes for x in (b.gamma_low,b.gamma_high))})
    rs = sorted({min_rho, level, *(y for b in boxes for y in (b.rho_low,b.rho_high)
                                   if min_rho < y < level)})
    covered = excluded = 0
    for (a,b),(c,d) in product(zip(gs,gs[1:]),zip(rs,rs[1:])):
        if any(box.contains(a,b,c,d) for box in boxes):
            covered += 1
        else:
            g = max(0,a,-b)
            require((g*g+2*MOMENT_UNIT**2)**2>d*d*(g*g+4*MOMENT_UNIT**2),
                    f"uncovered parameter rectangle {(a,b,c,d)}")
            excluded += 1
    return covered, excluded

def cubic_ray(slopes, cost, sign):
    """Expand the polynomial without intercept at x=sign*(4+s)."""
    linear, quadratic, signed_cube, absolute_cube = slopes
    a = sign*linear
    k = sign*signed_cube+absolute_cube+cost
    return (a*R+quadratic*R**2+k*R**3, a+2*quadratic*R+3*k*R**2, quadratic+3*k*R, k)

def intercept(d, slopes, cost, heights, left_height, right_height):
    """Maximum required intercept in units of 1/(UNIT*3*d^3)."""
    den = 3*d**3
    a,b,c,e = slopes
    candidates = []
    for sign, height in ((-1,left_height),(1,right_height)):
        constant, *higher = cubic_ray(slopes,cost,sign)
        require(min(higher)>=0,"a polynomial misses an unbounded ray")
        candidates.append(den*(height-constant))
    best = max(candidates)
    heights = iter(heights)
    for first,last,k in ((-R*d,0,c-e-cost),(0,R*d,c+e+cost)):
        # In a cell, the cubic Bernstein ordinates are p(l), p(l)+p'(l)/(3d),
        # p(r)-p'(r)/(3d), p(r). All quantities below use the denominator den.
        lin, quad = a*d*d, b*d
        i = first
        value = 3*i*(lin+i*(quad+k*i))
        derivative = lin+2*quad*i+3*k*i*i
        for j in range(first+1,last+1):
            end = 3*j*(lin+j*(quad+k*j))
            slope = lin+2*quad*j+3*k*j*j
            lower = min(value,value+derivative,end-slope,end)
            best = max(best,den*next(heights)-lower)
            value,derivative = end,slope
    return best

def read_rows(raw, stages, window, d):
    grids = [dict() for _ in range(stages)]
    rows = csv.reader(io.StringIO(raw.decode('ascii')))
    require(next(rows)==['stage','threshold','a1','a2','a3','a4'],"unexpected coefficient columns")
    for row in rows:
        require(len(row)==6,"malformed coefficient row")
        m,h,*slopes = map(int,row)
        require(1<=m<=stages,"invalid stage")
        lo = (window[0]-(stages-m)*R)*d
        hi = (window[1]+(stages-m)*R)*d
        require(lo<=h<=hi and h not in grids[m-1],"duplicate or out-of-range threshold")
        grids[m-1][h] = tuple(slopes)
    return grids

def apply_stage(m, low, high, d, box, cost, rows, old_low, old):
    """A missing row uses Cantelli, the elementary bound F<=1 and CDF monotonicity."""
    den = 3*d**3
    old_cap = UNIT+ceil_div(-(m-1)*cost*box.rho_low,MOMENT_UNIT)
    charge = ceil_div(-m*cost*box.rho_low,MOMENT_UNIT)
    result = []
    for h in range(low,high+1):
        cap = UNIT if h>=0 else ceil_div(UNIT*m*d*d,m*d*d+h*h)
        bound = cap+charge
        if h in rows:
            if m==1:
                heights = (UNIT if i<h else 0 for i in range(-R*d,R*d))
                right = UNIT if h>=R*d else 0
            else:
                start, end = h-(R*d-1)-old_low, h+R*d-old_low+1
                require(0<start<end<=len(old),"missing predecessor")
                heights = reversed(old[start:end])
                right = old[start-1]
            slopes = rows[h]
            offset = intercept(d,slopes,cost,heights,old_cap,right)
            expected = ceil_div(offset*MOMENT_UNIT+den*box.expectation(slopes),den*MOMENT_UNIT)
            bound = min(bound,expected)
        result.append(bound)
    for j in range(len(result)-2,-1,-1):
        result[j] = min(result[j],result[j+1])
    return result

def verify_box(box, d, grids, window, targets, cost, observer=None):
    old_low, old = 0, []
    margins = {}
    for m,rows in enumerate(grids,1):
        low = (window[0]-(len(grids)-m)*R)*d
        high = (window[1]+(len(grids)-m)*R)*d
        upper = apply_stage(m,low,high,d,box,cost,rows,old_low,old)
        if observer:
            observer(m,low,upper)
        if m in targets:
            extra = (target(m)-Q(m*cost,UNIT))*Q(box.rho_low,MOMENT_UNIT)
            require(extra>=0,"wrong sign on the remaining moment charge")
            # Zero is also a lower bound for the normal CDF in the far left tail.
            gaps = (max(Q(0),normal_lower(m,Q(h,d)))+extra-Q(upper[h+1-low],UNIT)
                    for h in range(window[0]*d,window[1]*d))
            margins[m] = min(gaps)
            require(margins[m]>0,f"target not proved at index {m} in {box}")
        old_low,old = low,upper
    return margins

def check_one_table(task):
    path,row,stages,window,targets,cost = task
    with zipfile.ZipFile(path) as archive:
        raw = archive.read(row['file'])
    d = row['divisions_per_unit']
    grids = read_rows(raw,stages,window,d)
    margins = verify_box(MomentBox(*row['box']),d,grids,window,targets,cost)
    return sum(map(len,grids)),margins


@dataclass(frozen=True)
class MomentBand:
    """Closed moment interval in units of 1/10000, with its required readouts."""
    lower: int
    upper: int
    targets: tuple
    trivial_above: bool


LOW_MOMENTS = MomentBand(MOMENT_UNIT, 11850, tuple(range(2, 8)), False)
HIGH_MOMENTS = MomentBand(11850, 8*MOMENT_UNIT, tuple(range(2, 10)), True)


def verify_cover(path, band, selected=None, jobs=1):
    """Prove each selected CDF inequality on its own union of closed rectangles."""
    require(type(jobs) is int and jobs > 0, "positive worker count required")
    selected = band.targets if selected is None else tuple(selected)
    require(selected and set(selected) <= set(band.targets), "invalid targets")
    domains = {m: [] for m in selected}
    tables = {}
    tasks = []
    with zipfile.ZipFile(path) as archive:
        manifest = json.loads(archive.read("index.json"))
        declared = (manifest.get("lower"), manifest.get("upper"), manifest.get("targets"))
        require(declared == (band.lower, band.upper, list(band.targets)), "different moment band")
        for batch in manifest["batches"]:
            readouts, stages = batch["targets"], batch["stages"]
            require(readouts and readouts == sorted(set(readouts)) and readouts[-1] == stages
                    and all(type(m) is int and m in band.targets for m in readouts), "invalid readouts")
            targets = tuple(m for m in selected if m in readouts)
            left, right = batch["window"]
            cost = batch["cost"]
            require(type(left) is int and type(right) is int and left < 0 < right
                    and type(cost) is int and cost >= 0, "invalid proof domain")
            for m in targets:
                allowance = target(m)
                require(Q(m*cost, UNIT) <= allowance, "excess moment charge")
                require(Q(m, m+left**2) <= allowance and 1-normal_lower(m,Q(right)) <= allowance,
                        "uncovered threshold outside the mesh")
                if band.trivial_above:
                    require(band.upper*allowance >= MOMENT_UNIT, "uncovered upper moment tail")
            for row in batch["rectangles"]:
                name, d = row["file"], row["divisions_per_unit"]
                require(type(d) is int and 1 <= d <= 2048, "invalid threshold mesh")
                layout = (d, stages, left, right)
                require(tables.setdefault(name, layout) == layout, "inconsistent layout for shared table")
                box = MomentBox(*row["box"])
                for m in targets:
                    domains[m].append(box)
                if targets:
                    tasks.append((path, row, stages, (left,right), targets, cost))
        require(sorted(archive.namelist()) == sorted({"index.json", *tables}), "archive inventory mismatch")

    coverage = {}
    for m, boxes in domains.items():
        require(boxes, "missing target")
        coverage[m] = check_partition(boxes, Q(band.upper,MOMENT_UNIT), band.lower)

    with (ProcessPoolExecutor(max_workers=jobs) if jobs > 1 else nullcontext()) as pool:
        results = list(pool.map(check_one_table,tasks) if pool else map(check_one_table,tasks))
    sizes = {task[1]["file"]: n for task,(n,_) in zip(tasks,results,strict=True)}
    for m in selected:
        gap = min(margins[m] for _,margins in results if m in margins)
        least = Q(gap.numerator*10**8//gap.denominator,10**8)
        covered, excluded = coverage[m]
        print(f"PASS n {m} rho in {Q(band.lower,MOMENT_UNIT)} {Q(band.upper,MOMENT_UNIT)} "
              f"rectangles {len(domains[m])} covered/excluded {covered} {excluded} "
              f"minimum raw slack {least}", flush=True)
    print(f"Stored cubics: {sum(sizes.values())} in {len(sizes)} tables.", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--data", type=Path, default=Path(__file__).with_name("conditioning-lower.zip"))
    parser.add_argument("--through", type=int, choices=(7,), default=7)
    parser.add_argument("--jobs", type=int, default=1, help="number of rectangles to verify concurrently")
    args = parser.parse_args()
    verify_cover(args.data, LOW_MOMENTS, jobs=args.jobs)
