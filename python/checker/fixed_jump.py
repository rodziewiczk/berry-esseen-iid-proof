"""Compare the perturbed sum with C_E at one actual binomial jump."""
from collections import Counter
from dataclasses import replace
from functools import lru_cache
from math import comb

from exact import InsufficientBounds, Interval, Q, bernoulli_variance, down, sqrt_down, sqrt_up
from staircase import incoming_ratio, profiles
from joint_moments import compare_joint
from phase import Window
from quartics import triangle_comparison
from small_steps import normal_lower


def mass(n, k, p):
    return comb(n,k)*p**k*(1-p)**(n-k)


@lru_cache(maxsize=16384)
def cumulative(n, k, p):
    return sum(mass(n,j,p) for j in range(k+1))


@lru_cache(maxsize=16384)
def mass_range(n, k, lo, hi):
    """Bounds on pi_k as p runs from lo to hi."""
    peak = min(hi, max(lo, Q(k, n)))
    return min(mass(n, k, lo), mass(n, k, hi)), mass(n, k, peak)


@lru_cache(maxsize=65536)
def reference_value(n, k, lo, hi, u):
    """Lower bound for [C_E rho_B/sqrt(n) + Phi(z) - F(k)]/pi_k."""
    mass_low, mass_high = mass_range(n, k, lo, hi)
    vmax = bernoulli_variance(Interval(lo, hi)).hi
    displacement = k + u - n*hi
    right_variance = hi * (1-hi)
    root = sqrt_up(right_variance) if displacement >= 0 else sqrt_down(right_variance)
    raw = (Q('.40972') * (1-2*vmax) / sqrt_up(n*vmax)
           + normal_lower(n, displacement/root) - cumulative(n, k, lo))
    if u == 0:
        raw = max(0, raw)  # Schulz's finite binomial inequality.
    return down(raw / (mass_high if raw >= 0 else mass_low), 10**10)


def check_cell(n, k, box, phase, raw, *, on_witness=None):
    """Try one upper polynomial over the whole phase interval and variance triangle."""
    lo, hi = box.p_low, box.p_high
    a, b = phase
    delta_lo = max(k-n*hi, raw.lo-b)
    delta_hi = min(k-n*lo, raw.hi-a)
    if delta_lo > delta_hi:
        return "no integer count", None
    variance = bernoulli_variance(Interval(lo, hi))
    mass_low, mass_high = mass_range(n, k, lo, hi)
    left = reference_value(n, k, lo, hi, a)
    right = reference_value(n, k, lo, hi, b)
    slope = (right-left)/(b-a)
    # S''(u) = -z phi(z)/(n v pi_k). Its positive part matters for a lower chord.
    negative_z = max(0, -delta_lo-a) / sqrt_down(n*variance.lo)
    curvature = min(Q('.243'), Q('.39895')*negative_z) / (n*variance.lo*mass_low)
    c = box.separation
    gain = (left-slope*a+curvature*a*b/2, -c*(slope-curvature*(a+b)/2), curvature*c*c/2)
    y0, y1 = -b/c, -a/c
    displacement = raw.intersect(Interval(delta_lo+a, delta_hi+b))
    window = Window(delta_lo, delta_hi, 0, 0, sqrt_down(Q(n))*mass_low)
    majorants = profiles(incoming_ratio(n, k, hi))
    try:
        result = triangle_comparison(box, window, Q(n), gain, y0, y1, majorants,
                                     fixed_reference=(displacement, sqrt_up(Q(n))*mass_high),
                                     on_witness=on_witness)
    except InsufficientBounds:
        return None
    if result is not None:
        return result
    if box.moments:
        return compare_joint(n, box, Interval(delta_lo, delta_hi), displacement,
                             Interval(window.mass, sqrt_up(Q(n))*mass_high),
                             gain, y0, y1, majorants)
    return None


def compare_at_counts(box, n, *, adjacent_counts=False, on_triangle=None):
    """Cover the box. On success, optionally report the accepted triangle comparisons."""
    p = Interval(box.p_low, box.p_high)
    v = bernoulli_variance(p)
    thresholds = Interval(-box.threshold_minus, box.threshold_plus)
    raw = thresholds.product(Interval(sqrt_down(v.lo), sqrt_up(v.hi+box.noise/n)))
    half = Q(1, 2)
    first = (n*p.lo + raw.lo - half).__ceil__()
    last = (n*p.hi + raw.hi + half).__floor__()
    if first > last:
        return Counter({"no integer count": 1}), None
    if first < 1 or last >= n:
        return None
    used = Counter()
    minimum = None
    witnesses = []

    def try_count(k, local, phase):
        if on_triangle is None:
            return check_cell(n, k, local, phase, raw)
        def remember(witness):
            witnesses.append((k, local, phase, witness))
        return check_cell(n, k, local, phase, raw, on_witness=remember)

    def cover(k, probabilities, phase, p_depth, u_depth):
        nonlocal minimum
        lo = max(probabilities.lo, (k+phase.lo-raw.hi)/n)
        hi = min(probabilities.hi, (k+phase.hi-raw.lo)/n)
        if lo > hi:
            used["no integer count"] += 1
            return True
        local = replace(box, p_low=lo, p_high=hi)
        result = try_count(k, local, phase)
        if result is None and (adjacent_counts or box.moments):
            for step in (1, -1):
                if 0 < k+step < n:
                    shifted = Interval(phase.lo-step, phase.hi-step)
                    result = try_count(k+step, local, shifted)
                    if result is not None:
                        break
        if result is not None:
            name, margin = result
            used[name] += 1
            if margin is not None:
                minimum = margin if minimum is None else min(minimum, margin)
            return True
        probabilities = Interval(lo, hi)
        if u_depth < 5 and (phase.hi-phase.lo > 4*n*(hi-lo) or p_depth == 4):
            return all(cover(k, probabilities, u, p_depth, u_depth+1) for u in phase.split(2))
        if p_depth < 4 and hi > lo:
            return all(cover(k, part, phase, p_depth+1, u_depth) for part in probabilities.split(2))
        return False

    for k in range(first, last+1):
        for phase in Interval(-half, half).split(2):
            if not cover(k, p, phase, 0, 0):
                return None
    for witness in witnesses:
        on_triangle(*witness)
    return used, minimum
