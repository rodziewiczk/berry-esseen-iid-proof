"""The average normal density across a binomial jump, for every n >= N."""
from dataclasses import dataclass

from exact import Interval, Q, ZERO, bernoulli_variance, require, sqrt_down, sqrt_up


@dataclass(frozen=True)
class NoiseBox:
    p_low: Q
    p_high: Q
    outward_left: Q
    outward_right: Q
    noise: Q
    separation: Q
    threshold_minus: Q
    threshold_plus: Q


@dataclass(frozen=True)
class Window:
    delta_low: Q
    delta_high: Q
    average_low: Q
    average_high: Q
    mass: Q


def signed_window(box, floor, phase_low, phase_high):
    """Enclose f(u)/u and sqrt(n) Pr(Bin(n,p)=k) throughout a closed box."""
    N = Q(floor)
    p = Interval(box.p_low, box.p_high)
    u = Interval(phase_low, phase_high)
    H = Interval(-box.threshold_minus, box.threshold_plus)
    require(0 < p.lo <= p.hi < 1 and N >= 2, "range of the binomial comparison")
    v = bernoulli_variance(p)
    w = Interval(v.lo, v.hi + box.noise/N)
    raw = H.product(Interval(sqrt_down(w.lo), sqrt_up(w.hi)))
    delta = Interval(raw.lo-u.hi, raw.hi-u.lo)
    d = delta.absolute().hi

    # r contains both p and k/n, hence every intermediate point in Taylor's theorem.
    r = Interval(p.lo+min(ZERO,delta.lo)/N, p.hi+max(ZERO,delta.hi)/N)
    require(0 < r.lo and r.hi < 1 and N*r.lo >= 1 and N*(1-r.hi) >= 1, "interior binomial count")
    V = bernoulli_variance(r)
    require((d+u.absolute().hi)**2 <= N*w.lo, "Gaussian density concave along the phase")
    mass = Q(".39894")/sqrt_up(V.hi) * (1-(d*d/2+Q(1,12))/(N*V.lo))

    # v(k/n) / w = 1 + [delta*(1-2p) - delta^2/n - lambda] / (n*w).
    drift = delta.product(Interval(1-2*p.hi, 1-2*p.lo))
    ratio_low = 1 + min(ZERO, drift.lo-d*d/N-box.noise)/(N*w.lo)
    ratio_high = 1 + max(ZERO, drift.hi)/(N*w.lo)
    require(mass > 0 and ratio_low > 0, "positive binomial prefactors")

    # n^2 I(k/n,p) = delta^2/(2v(xi)). Bound the error on replacing v(xi) by w.
    derivative = max(abs(1-2*t) for t in r)
    error = d*d*(box.noise + derivative*d)/(2*N*w.lo*V.lo)
    # Jensen in the exponent gives u*(delta+u/3) in the lower price.
    # Concavity of the Gaussian density gives u*(delta+u/4) in the upper price.
    lower_term = u.product(Interval(delta.lo+u.lo/3, delta.hi+u.hi/3))
    upper_term = u.product(Interval(delta.lo+u.lo/4, delta.hi+u.hi/4))
    lower = -error - max(ZERO,lower_term.hi)/(2*w.lo)
    upper = error - min(ZERO,upper_term.lo)/(2*w.lo) + 1/(12*V.lo)
    require(1+lower/N > 0 and upper < N, "positive average-density enclosure")
    return Window(delta.lo, delta.hi, sqrt_down(ratio_low)*(1+lower/N),
                  sqrt_up(ratio_high)/(1-upper/N), mass)

