"""Bound incoming binomial masses and majorize the crossing staircase."""
from functools import lru_cache
from math import comb

from bernstein import lower_bound
from exact import Q, require, up


def shifted_ray(poly, origin, direction):
    return tuple(sum(poly[j]*comb(j,k)*origin**(j-k)*direction**k for j in range(k,5)) for k in range(5))

def dominates_steps(poly, ratio, contacts=()):
    """Check all plateaus, including their higher closed endpoints."""
    nodes = sorted({*(Q(i, 2) for i in range(-6, 7)), *(x for x in contacts if -3 < x < 3)})
    for left, right in zip(nodes, nodes[1:]):
        diff = list(poly)
        if right <= -2:
            diff[1] += ratio
        elif right <= -1:
            diff[0] -= ratio
        elif left >= 0:
            diff[0] += 1
        if lower_bound(diff,left,right) < 0:
            return False
    outgoing, incoming = list(poly), list(poly)
    outgoing[0] += 1
    incoming[1] += ratio
    return min(shifted_ray(incoming,-3,-1) + shifted_ray(outgoing,3,1)) >= 0


def uniform_mass_ratio(floor, p_low, p_high, delta_low):
    """Bound pi[k+j]/pi[k] for all j >= 1 and n >= floor on this cell."""
    denominator = (floor*p_low + delta_low + 1)*(1-p_high)
    require(denominator > 0 and p_high-delta_low <= 2,
            "only the first incoming mass ratio may exceed one")
    excess = max(0, p_high-delta_low-1) / denominator
    return up(1+excess, 64)


def incoming_ratio(n, k, upper_probability):
    """Bound pi[j]/pi[k] for every j > k and every p in the probability interval."""
    h = upper_probability
    mode = ((n + 1) * h).__floor__()
    peak = min(n, max(k + 1, mode))
    ratio = Q(comb(n, peak), comb(n, k)) * (h / (1 - h)) ** (peak - k)
    return up(ratio, 64)


def central_profile(s, t):
    """P(x)=x(x+s)^2(Ax-B), with P(t)=-1 and P'(t)=0."""
    A = (3 * t + s) / (t**2 * (t + s)**3)
    B = 2 * (2 * t + s) / (t * (t + s)**3)
    return (Q(0), -B * s**2, A * s**2 - 2 * B * s, 2 * A * s - B, A)


def hermite(ratio, b):
    """Quartic with contact at -1, 0 and 1 and a horizontal tangent at 1."""
    eta = (3 - ratio) / 4
    return (Q(0), eta+b-2, 1-2*eta-b, eta-b, b)


def candidates(ratio):
    for z in (0, 1, -1, 2, -2, 3, -3):
        z = Q(z, 8)
        a = ratio / (1 + z)**2
        yield 'incoming square', (a * z**2, -2 * a * z, a, Q(0), Q(0)), (z,)
    for t in (4, 6, 5, 7, 3, 8):
        t = Q(t, 4)
        if 2/t + 1/t**2 >= ratio:
            yield 'outgoing square', (Q(0), -2/t, 1/t**2, Q(0), Q(0)), (t,)
    for b in (Q(2, 5), Q(6, 5), Q(4, 5), Q(1, 4)):
        yield 'Hermite', hermite(ratio, b), ()
    for s in (2, 1, 3, 0, 4, 5):
        s = Q(s, 8)
        lo, hi = Q(1, 8), Q(3)
        for _ in range(10):
            t = (lo + hi) / 2
            poly = central_profile(s, t)
            at_minus_one = sum(a * (-1)**j for j, a in enumerate(poly))
            if at_minus_one >= ratio:
                lo = t
            else:
                hi = t
        yield 'central tangency', central_profile(s, lo), (-s, lo)


@lru_cache(maxsize=256)
def profiles(ratio):
    """Retain a candidate only after checking both rays and every intervening step."""
    return tuple((name, poly) for name, poly, contacts in candidates(ratio)
                 if dominates_steps(poly, ratio, contacts))
