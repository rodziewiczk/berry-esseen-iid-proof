"""Check the binomial comparison on a prescribed moment range or uniform tail."""
import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from dataclasses import dataclass, replace

from budget import conserve
from clusters import acquire, enclose_law
from contact import ray_excluded, shrink_ray
from enclosures import NoiseTriangle
from quartics import compare_group
from exact import (EmptyCell, InsufficientBounds, HALF, Interval, ONE, Q,
                   SIGMA_LO, SIGMA_HI, ZERO, bernoulli_variance, down, require,
                   sqrt_down, sqrt_up, up)
from fourier import gaussian_low, whole_periods
from fixed_jump import compare_at_counts
from seed import MAX_RHO, UnresolvedGap, hull, project, signed_boxes


@dataclass(frozen=True)
class Cover:
    floor: int
    moment_cap: Q
    support_radius: Q
    moment_subdivisions: tuple[int, int, int]
    probability_strips: int
    refinement_passes: int
    fixed_index: bool = False
    joint_moments: bool = False
    adjacent_counts: bool = False
    use_measured_moments: bool = False
    use_heat_bound: bool = False
    use_rounded_mean: bool = False


ALL_MOMENTS = Cover(19, MAX_RHO, Q(13,3), (24, 32, 14), 840, 14,
                    use_measured_moments=True)


def fixed_cover(n, cap, radius, grid, strips):
    return Cover(n, cap, radius, grid, strips, ALL_MOMENTS.refinement_passes, fixed_index=True)


FIXED = {}
for n in (8,9):
    FIXED[n] = replace(fixed_cover(n, Q(237,200), Q(3), (12,16,8), 420), joint_moments=True)
FIXED[10] = replace(ALL_MOMENTS, floor=10, moment_cap=Q(71,50), support_radius=Q(3),
                    fixed_index=True, adjacent_counts=True, joint_moments=True, use_heat_bound=True)
FIXED[11] = replace(fixed_cover(11, Q(71,50), Q(3), (12,16,8), 420), joint_moments=True,
                    adjacent_counts=True, use_measured_moments=True, use_heat_bound=True)
FIXED[12] = replace(ALL_MOMENTS, floor=12, moment_cap=Q(71,50), support_radius=Q(7,2),
                    fixed_index=True, adjacent_counts=True)
for n in (13, 14):
    FIXED[n] = replace(ALL_MOMENTS, floor=n, support_radius=Q(4), fixed_index=True,
                       adjacent_counts=True, joint_moments=True, use_heat_bound=True,
                       use_rounded_mean=(n == 13))
for n in range(15, 20):
    FIXED[n] = replace(ALL_MOMENTS, floor=n, fixed_index=True, adjacent_counts=(n < 19))
for n, radius in ((20, Q(9, 2)), (21, Q(22, 5))):
    FIXED[n] = replace(ALL_MOMENTS, floor=n, support_radius=radius, fixed_index=True,
                       use_measured_moments=False)


def final_box(N,p,geometry,rho,beta,radius,bounds, *, use_heat_bound=False):
    """Spend nD jointly on the endpoint displacement and the noise variance."""
    require(0 < p.lo <= p.hi < 1, "both clusters have positive probability")
    v = bernoulli_variance(p)
    theta = geometry.variance.cap
    inward = geometry.inward
    require(inward < HALF,"central separation")
    H = max(bounds.minus,bounds.plus)
    ell = sqrt_down((1-theta)/v.hi)
    left = max(inward,shrink_ray(radius,Q(5,4),rho,beta.lo,False,N,H,use_heat_bound=use_heat_bound)/ell-p.lo)
    right = max(inward,shrink_ray(radius,Q(5,4),rho,beta.hi,True,N,H,use_heat_bound=use_heat_bound)/ell-(1-p.hi))
    available = N*(bounds.defect-geometry.binary_cost)
    if available <= 0:
        return None
    require(0 <= theta < 1, "positive spacing of the conditional means")
    # lambda_j = n*w*theta_j. Use exactly the two prices already
    # established when the original variances were bounded.
    max_w = v.hi / (1 - theta)
    caps = [max_w*available/price for price in
            (geometry.variance.negative_price,geometry.variance.positive_price)]
    U = max(caps)
    cost = geometry.binary_cost
    index_ceiling = N*bounds.defect/cost if cost else None
    separation = 1-inward
    return NoiseTriangle(p.lo,p.hi,up(left,10**5),up(right,10**5),
                    up(U,10**5),down(separation,10**5),
                    up(bounds.minus,10**5),up(bounds.plus,10**5),up(caps[0],10**5),up(caps[1],10**5),
                    index_ceiling=index_ceiling)


def finish(cover,p,seed):
    N = cover.floor
    rho,abs_beta = seed.rho.hi,seed.beta.absolute().hi
    rho_lo,gamma_hi = seed.rho.lo,seed.gamma.hi
    radius,theta,bounds = cover.support_radius,seed.theta,seed.bounds
    neg_radius=pos_radius=radius
    old = None
    for _ in range(cover.refinement_passes):
        H = max(bounds.minus,bounds.plus)
        beta = seed.beta.intersect(Interval(1-2*p.hi-2*(1-p.hi)*theta,
                                             1-2*p.lo+2*p.lo*theta))
        neg_radius = shrink_ray(neg_radius,Q(5,4),rho,beta.lo,False,N,H,8,use_heat_bound=cover.use_heat_bound)
        pos_radius = shrink_ray(pos_radius,Q(5,4),rho,beta.hi,True,N,H,8,use_heat_bound=cover.use_heat_bound)
        radius = max(neg_radius,pos_radius)
        radii = neg_radius,pos_radius
        geometry = acquire(p,theta,bounds.defect,seed,rho_lo,gamma_hi,old,radii)
        law = enclose_law(geometry,radii,bounds.defect,rho,abs_beta,seed)
        low = gaussian_low(N,radius,law.fourth,*law.gamma.absolute())
        v = bernoulli_variance(p)
        gap = geometry.left+geometry.right
        high = whole_periods(N,2*v.lo,1/v.lo,gap,law.fourth)
        bounds = conserve(N,law.rho,law.beta,law.gamma,law.linear,law.omega,
                          low,high,bounds,geometry.binary_cost,use_affine_score=cover.use_measured_moments,
                          fixed_rounded_mean=cover.fixed_index and cover.use_rounded_mean)
        rho,abs_beta = law.rho.hi,law.beta.absolute().hi
        rho_lo,gamma_hi = law.rho.lo,law.gamma.hi
        theta,old = geometry.variance.cap,geometry
        geometry = acquire(p,theta,bounds.defect,seed,rho_lo,gamma_hi,old,radii)
    box = final_box(N,p,geometry,rho,law.beta,radius,bounds,use_heat_bound=cover.use_heat_bound)
    if cover.use_measured_moments and box is not None:
        box = replace(box, rho_lower=law.rho.lo)
    if cover.joint_moments and box is not None:
        moments = tuple(Interval(down(x.lo,10**5),up(x.hi,10**5))
                        for x in (law.rho,law.beta,law.gamma))
        return replace(box,moments=moments)
    return box


def verify_rays(floor, moment_cap, radius, *, use_heat_bound=False):
    """Use the necessary sign-moment bound on both outward contact rays."""
    square = (moment_cap*sqrt_up(moment_cap**2 + 8) - moment_cap**2 - 2)/2
    beta = sqrt_up(square)
    require((1 + beta**2)**2 >= moment_cap**2*(1 - beta**2), "signed moment bound")
    for positive in (False, True):
        bound = beta if positive else -beta
        require(ray_excluded(radius, positive, moment_cap, bound, floor, use_heat_bound=use_heat_bound), "support ray")


def project_moments(cover, intervals, counts):
    """Associate each initial moment box with every probability strip it can meet."""
    strips = len(intervals)
    sources = [[] for _ in intervals]

    def visit(fields, depth):
        try:
            projection, row = project(cover.floor, cover.support_radius, *fields,
                                      use_measured_moments=cover.use_measured_moments,
                                      use_heat_bound=cover.use_heat_bound,
                                      fixed_rounded_mean=cover.fixed_index and cover.use_rounded_mean)
        except EmptyCell:
            counts["inconsistent moment boxes"] += 1
            return
        except UnresolvedGap:
            require(depth < 9, "no gap on this moment box")
            widths = [(axis.hi-axis.lo)/scale for axis,scale in zip(fields,(1,1,2))]
            axis = widths.index(max(widths))
            counts["moment bisections"] += 1
            for half in fields[axis].split(2):
                visit((*fields[:axis],half,*fields[axis+1:]), depth+1)
            return

        counts["projected moment boxes"] += 1
        first = max(0,(strips*projection.lo).__ceil__()-1)
        stop = min(strips,(strips*projection.hi).__floor__()+1)
        for i in range(first, stop):
            common = intervals[i].intersect(projection)
            if row.mean.lo**2 <= bernoulli_variance(common).hi:
                sources[i].append(row)

    for fields in signed_boxes(cover.support_radius, cover.moment_cap, cover.moment_subdivisions):
        counts["initial moment boxes"] += 1
        visit(fields,0)
    return sources


def subdivide_sources(rows):
    """Partition a list of original moment enclosures; both children retain their full boxes."""
    def center(row, field):
        axis = getattr(row,field)
        return (axis.lo+axis.hi)/2
    def spread(field):
        values = [center(row,field) for row in rows]
        return (max(values)-min(values))/(2 if field=="gamma" else 1)
    field = max(("rho","beta","gamma"),key=spread)
    ordered = sorted(rows,key=lambda row:center(row,field))
    middle = len(ordered)//2
    return ordered[:middle],ordered[middle:]


def verify_strips(cover, strips, show_rows, *, on_triangle=None):
    """Verify every assigned probability strip against all moment boxes projected onto it."""
    counts,profiles = Counter(),Counter()
    minimum = None

    def verify(p, rows, threshold=None, h_depth=0, group_depth=0):
        nonlocal minimum
        if threshold is not None:
            rows = [r for r in rows if -r.bounds.minus <= threshold.hi and r.bounds.plus >= threshold.lo]
        if not rows:
            counts["empty projections"] += 1
            return
        initial = hull(rows,p)
        domain = Interval(-initial.bounds.minus,initial.bounds.plus)
        if threshold is not None:
            domain = domain.intersect(threshold)
            bounds = replace(initial.bounds,minus=-domain.lo,plus=domain.hi)
            initial = replace(initial,bounds=bounds)
        try:
            box = finish(cover,p,initial)
        except EmptyCell:
            counts["excluded enclosures"] += 1
            return
        except InsufficientBounds:
            result = None
        else:
            if box is None:
                counts["no conditional variance"] += 1
                return
            if cover.fixed_index:
                result = compare_at_counts(box, cover.floor, adjacent_counts=cover.adjacent_counts,
                                           on_triangle=on_triangle)
            else:
                result = compare_group(box,cover.floor)
        if result is not None:
            used,margin = result
            profiles.update(used)
            if margin is not None:
                minimum = margin if minimum is None else min(minimum,margin)
            counts["verified binomial enclosures"] += 1
            if show_rows:
                print(*(str(x) for x in vars(box).values()),sep=",")
            return

        if h_depth < 2 or (group_depth >= 4 and h_depth < 4):
            counts["threshold bisections"] += 1
            for half in domain.split(2):
                verify(p,rows,half,h_depth+1,group_depth)
        elif len(rows)>1:
            counts["moment regroupings"] += 1
            for group in subdivide_sources(rows):
                verify(p,group,domain,h_depth,group_depth+1)
        else:
            require(h_depth < 6,f"unresolved binomial comparison on {p}, {domain}")
            counts["threshold bisections"] += 1
            for half in domain.split(2):
                verify(p,rows,half,h_depth+1,group_depth)

    for p,rows in strips:
        if rows:
            counts["nonempty probability strips"] += 1
            verify(p,rows)
    return counts,profiles,minimum


def run(cover=ALL_MOMENTS, show_rows=False, jobs=1):
    require(jobs >= 1, "positive worker count required")
    require(SIGMA_LO**2 < 10 < SIGMA_HI**2,"enclosure of sqrt(10)")
    verify_rays(cover.floor,cover.moment_cap,cover.support_radius,use_heat_bound=cover.use_heat_bound)
    counts,profiles = Counter(),Counter()
    intervals = tuple(Interval(ZERO,ONE).split(cover.probability_strips))
    sources = project_moments(cover,intervals,counts)
    strips = list(zip(intervals, sources, strict=True))
    if jobs == 1:
        results = [verify_strips(cover, strips, show_rows)]
    else:
        # A difficult strip can take longer than dozens of easy neighbors.
        # Schedule strips individually and merge results in probability order.
        with ProcessPoolExecutor(max_workers=jobs) as pool:
            tasks = [pool.submit(verify_strips, cover, [strip], show_rows)
                     for strip in strips if strip[1]]
            results = [task.result() for task in tasks]
    margins = []
    for local_counts, local_profiles, margin in results:
        counts.update(local_counts)
        profiles.update(local_profiles)
        if margin is not None:
            margins.append(margin)
    require(counts["nonempty probability strips"] == sum(bool(rows) for rows in sources),
            "incomplete probability strip coverage")
    require(bool(margins), "no terminal comparison reached")
    minimum = min(margins)
    domain = f"n = {cover.floor}" if cover.fixed_index else f"every n >= {cover.floor}"
    print(f"PASS for {domain} and rho <= {cover.moment_cap}.")
    print("Probability strips:",len(intervals))
    for name,value in sorted(counts.items()):
        print(f"  {name}: {value}")
    print("Phase cells:",sum(profiles.values()),"by majorant:",dict(profiles))
    print("Minimum surplus per unit variance >=",down(minimum,10**8))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--fixed", type=int, choices=sorted(FIXED),
                       help="verify the prescribed moment interval at this index")
    group.add_argument("--all-fixed", action="store_true",
                       help="verify the prescribed moment intervals at all fixed indices")
    parser.add_argument("--rows", action="store_true", help="print the proven bounds on each surviving strip")
    parser.add_argument("--jobs", type=int, default=1, help="number of workers for independent probability strips")
    args = parser.parse_args()
    if args.all_fixed:
        for n in sorted(n for n in FIXED if n < ALL_MOMENTS.floor):
            run(FIXED[n], args.rows, args.jobs)
    else:
        run(ALL_MOMENTS if args.fixed is None else FIXED[args.fixed], args.rows, args.jobs)
