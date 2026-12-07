"""Compare the noise cost and the Gaussian gain on a uniform phase cell."""
from dataclasses import dataclass, replace
from fractions import Fraction as Q

from bernstein import lower_bound
from exact import InsufficientBounds, Interval, bernoulli_variance, require, score_upper, sqrt_down, sqrt_up
from phase import signed_window
from staircase import profiles, uniform_mass_ratio


def noise_vertices(box, window, floor, *, fixed_reference=None, use_cubic=True):
    """Return conditional-variance vertices as (lambda, EW²/c², x/c, normalization cost)."""
    l,h = box.p_low,box.p_high
    vmin,vmax = bernoulli_variance(Interval(l,h))
    wmax = vmax + box.noise/floor
    d0,d1 = window.delta_low,window.delta_high
    weights = ((1+min(0,-d1)/(floor*(1-h)),1+max(0,-d0)/(floor*(1-h))),
               (1+min(0,d0)/(floor*l),1+max(0,d1)/(floor*l)))
    require(min(*weights[0],*weights[1])>0, 'nonpositive binomial weights')
    scale_low = Q('.4095')/(wmax*sqrt_up(wmax))
    scale_high = score_upper(floor)/(vmin*sqrt_down(vmin))
    normal_cost = Q('.39895')*max(0,d1)/(2*vmin*sqrt_down(vmin))
    if fixed_reference is not None:
        # T is C_E, the normal displacement is delta+u, and b_k has both bounds.
        displacement, mass_upper = fixed_reference
        scale_low = Q('.40972') / (wmax * sqrt_up(wmax))
        scale_high = Q('.40974') / (vmin * sqrt_down(vmin))
        normal_cost = Q('.39895') * max(0, displacement.hi) / (2*vmin*sqrt_down(vmin))
        if displacement.hi < 0:
            density = Q('.39894') * max(0, 1-displacement.absolute().hi**2/(2*floor*vmin))
            normal_cost = density * displacement.hi / (2*wmax*sqrt_up(wmax))
    cube_loss = 3*(1-2*vmin)*box.noise/(8*floor*vmin)
    c = box.separation
    result = []
    for sign, prob, cap, supports, omega in (
        (-1,l,box.lower_noise,(-box.outward_left,1-c),weights[0]),
        (1,1-h,box.upper_noise,(c-1,box.outward_right),weights[1])):
        require(cap>0, 'positive conditional variance intercept required')
        for x in supports:
            cube = 3*prob + sign*x - 3*(1-2*vmin)/2 - cube_loss
            numerator = normal_cost
            if use_cubic:
                numerator -= min(scale_low*cube,scale_high*cube)
            price = max(0,numerator)/(floor*window.mass)
            if fixed_reference is not None:
                mass_bound = window.mass if numerator >= 0 else mass_upper
                price = numerator / (floor*mass_bound)
            for factor in omega:
                result.append((cap,factor*cap/c**2,x/c,price))
    return result

def cost(poly, variance, displacement):
    """Upper bound for E[P(y+W/c)] as a polynomial in the fixed phase y."""
    a,b,c,d,e = poly
    x,t=displacement,variance
    return [a+t*(c+d*x+e*(x*x+3*t)), b+t*(3*d+4*e*x), c+6*t*e, d, e]


def measured_credit(box, window, floor, mass_upper=None):
    """Lower bound on T*(rho-rho_B)/b_k when the measured excess is positive."""
    if box.rho_lower is None:
        return Q(0)
    v = bernoulli_variance(Interval(box.p_low, box.p_high)).lo
    excess = box.rho_lower - (1-2*v)/sqrt_down(v)
    if excess <= 0:
        return Q(0)
    if mass_upper is None:
        # Stirling: b_k <= phi(0)/sqrt(r*(1-r)), r=k/n=p+delta/n.
        r = Interval(box.p_low + min(0,window.delta_low)/floor,
                     box.p_high + max(0,window.delta_high)/floor)
        mass_upper = Q('.39895') / sqrt_down(bernoulli_variance(r).lo)
    return Q('.40972') * excess / mass_upper


@dataclass(frozen=True)
class TriangleWitness:
    """Exact inputs of the accepted polynomial comparison, in ascending power order."""
    family: str
    phase: tuple
    gain: tuple
    credit: Q
    majorant: tuple
    vertices: tuple


def triangle_comparison(box, window, floor, gain, y0, y1, majorants, *,
                        fixed_reference=None, on_witness=None):
    """Compare a quadratic gain and a quartic cost at the three variance vertices."""
    vertices = noise_vertices(box, window, floor, fixed_reference=fixed_reference)

    def test(vertices, credit):
        def difference(poly, price=0):
            coefficients = [-a for a in poly]
            for i, a in enumerate(gain):
                coefficients[i] += a
            coefficients[0] += credit - price
            return lower_bound(coefficients, y0, y1)

        for name, poly in majorants:
            if difference(poly) < 0:
                continue
            margins = []
            for amount, variance, tilt, price in vertices:
                margin = difference(cost(poly, variance, tilt), amount*price) / amount
                if margin <= Q(1,10000):
                    break
                margins.append(margin)
            else:
                if on_witness is not None:
                    on_witness(TriangleWitness(name, (y0, y1), tuple(gain), credit,
                                               tuple(poly), tuple(vertices)))
                return name, min(margins)
        return None

    result = test(vertices, Q(0))
    if result is not None:
        return result

    # Choose one way of paying for the whole triangle, including its origin.
    mass_upper = None if fixed_reference is None else fixed_reference[1]
    credit = measured_credit(box, window, floor, mass_upper)
    if credit == 0:
        return None
    vertices = noise_vertices(box, window, floor, fixed_reference=fixed_reference, use_cubic=False)
    result = test(vertices, credit)
    if result is None:
        return None
    name, margin = result
    return 'measured moment: ' + name, margin


def comparison(box, floor, phase):
    u=phase
    w=signed_window(box,floor,u.lo,u.hi)
    l,h,d=box.p_low,box.p_high,w.delta_low
    ratio = uniform_mass_ratio(floor, l, h, d)
    require(u.hi<=0 or u.lo>=0,'phase must have one sign')
    average=w.average_high if u.hi<=0 else w.average_low
    c=box.separation
    y0,y1=-u.hi/c,-u.lo/c
    gain = (Q(0), -c*average)
    result = triangle_comparison(box, w, floor, gain, y0, y1, profiles(ratio))
    if result is not None:
        return result
    raise InsufficientBounds(f'no majorant passed on {box}, {phase}')

def first_possible_index(box, floor, phase):
    """Exclude early sample sizes for which k = n*p + H*sqrt(w) - u cannot be an integer."""
    variance = bernoulli_variance(Interval(box.p_low, box.p_high))
    thresholds = Interval(-box.threshold_minus, box.threshold_plus)
    raw = thresholds.product(Interval(sqrt_down(variance.lo), sqrt_up(variance.hi+box.noise/floor)))
    for n in range(floor, floor+12):
        first_count = (n*box.p_low + raw.lo - phase.hi).__ceil__()
        last_count = (n*box.p_high + raw.hi - phase.lo).__floor__()
        if first_count <= last_count:
            return n
    return floor+12


def compare_group(box,floor):
    """Return one complete proof for this probability block, or request a finer block."""
    from collections import Counter
    used=Counter()
    least=None
    def cover(h,u,depth):
        nonlocal least
        part=replace(box,threshold_minus=-h.lo,threshold_plus=h.hi)
        local_floor = first_possible_index(part, floor, u)
        part = part.with_index_floor(floor, local_floor)
        if part is None:
            used["no possible sample size"] += 1
            return True
        try:
            name,margin=comparison(part,Q(local_floor),u)
        except InsufficientBounds:
            if depth<4:
                return all(cover(h,sub,depth+1) for sub in u.split(2))
            if depth<6:
                return all(cover(sub,u,depth+1) for sub in h.split(2))
            return False
        used[name]+=1
        if margin is not None:
            least=margin if least is None else min(least,margin)
        return True
    horizons=Interval(-box.threshold_minus,box.threshold_plus)
    if not all(cover(horizons,u,0) for u in Interval(Q(-1,2),Q(1,2)).split(2)):
        return None
    return used,least
