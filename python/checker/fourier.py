"""Bounds on the smooth payoff, uniform over every index n >= N."""
from fractions import Fraction as Q
from functools import lru_cache

from exact import ZERO, down, up, sqrt_down, sqrt_up


TAYLOR_CUTOFF = Q(4,5)
SEPARATION_EVENT = Q(3,4)


def pearson_fifth_bound(radius, fourth, lower_skew, upper_skew):
    """Bound |10 E[X³]-E[X⁵]| by the two outer vertices of the Pearson triangle."""
    r = max(radius, 2*upper_skew)
    slope = 10-2*fourth

    def quadratic_maximum(linear, curvature):
        # The maximum on the feasible skewness interval is at the clipped vertex.
        vertex = max(lower_skew, min(upper_skew, linear/(2*curvature)))
        return linear*vertex-curvature*vertex**2

    positive = quadratic_maximum(slope, r-upper_skew)
    negative = quadratic_maximum(-slope, r+lower_skew)
    return r*(fourth-1) + max(positive,negative)


@lru_cache(maxsize=16384)
def gaussian_low(N, R, M, l, g):
    """Integrate the quartic and quintic Taylor coefficients against a Gaussian.

    M bounds the fourth moment and R bounds the absolute support radius.
    The absolute skewness belongs to [l,g].  The returned triple bounds
    the constant, |H| and inverse-square-root terms in the Fourier integral.
    """
    if not (N>2 and 0<=l<=g<=Q("1.85") and 1+l*l<=M<=Q("11.1") and R>g):
        raise ValueError("invalid input to low-frequency estimate")
    I = sqrt_up(Q(11,7))
    factor = Q(N,N-1)*sqrt_up(Q(N,N-1))

    z_abs = pearson_fifth_bound(R,M,l,g)/120
    a_abs = max(abs(3-M),abs(2-l*l))/24
    # Apply Cauchy--Schwarz to X^2 under the weight R^2-X^2.
    # Intersect the input bound with E X^4 <= R^2 E X^2.
    M = min(M,R**2)
    sixth = R**2*M - (R**2-M)**2/(R**2-1) if R > 1 else Q(1)
    leading = I*(z_abs+a_abs*g/2)
    t = TAYLOR_CUTOFF
    error = sixth/720 + g*g/72 + (Q(1,2)+g*g*t*t/36)**3/6
    amplitude = sqrt_up(a_abs*a_abs+t*t*z_abs*z_abs) + t*t*error
    first_rate = Q(N-1,2*N)
    a = (M+3)/12
    s = 1-a*t*t
    if s <= 0 or t > 1:
        raise ValueError("the characteristic-function damping needs 0 < 1-a*t^2 and t <= 1")
    # -log(1-y) >= y + y^2/2 with y=u^2*(1-a*u^2).
    loss = max(ZERO,a/2-s*s/4)
    second_rate = (Q(1,2)-loss*t*t)*(1-Q(2,N))
    if not (z_abs>=0 and 0<second_rate<Q(1,2)):
        raise ValueError("invalid Taylor enclosure")
    constant = factor*leading+Q(251,17280)*g**3
    slope = factor*I*a_abs+Q(251,4800)*g*g
    rest = error/(2*first_rate**2) + amplitude**2/(2*second_rate**3)
    return constant,slope,rest


@lru_cache(maxsize=32768)
def exp_negative(x):
    """Upper bound for exp(-x) from a positive Taylor sum for exp(x)."""
    if x < 0:
        raise ValueError("the exponent must be nonnegative")
    y = down(min(Q(64),x),10**6)
    term = total = Q(1)
    for j in range(1,45):
        term *= y/j
        total += term
    return up(1/total,10**13)


def decay(N,rate):
    """Upper bound for sqrt(n) exp(-n*rate) for every n >= N."""
    if rate <= 0:
        raise ValueError("nonpositive decay rate")
    if 2*N*rate >= 1:
        return sqrt_up(Q(N))*exp_negative(N*rate)
    return 1/sqrt_down(Q(16,3)*rate)  # e > 8/3 at the global maximum


def tail_factor(x):
    """Bound E[V/(x+V)] for an exponential random variable of mean one."""
    return (x+2)/(x*x+4*x+2)


@lru_cache(maxsize=16384)
def periods_from(N,alpha,pair_second,distance,M,t):
    """Characteristic-function tail above t from an event on two independent copies.

    The event has probability at least alpha, separation at least distance
    and conditional mean squared separation at most pair_second.
    """
    if not (N>2 and 0<alpha<=1 and pair_second>0 and distance>0 and 1<=M<=Q("11.1")):
        raise ValueError("invalid input to high-frequency estimate")
    # Pair the left and right sides of each positive sine period.
    s = N*alpha
    common = sqrt_up(Q(22,7)/(8*alpha))
    outer = decay(N,alpha/2)
    mass = common+outer*min(Q(1,2),1/s)
    second = common/(16*s)+outer*min(Q(7,96),1/(16*s)+3/(8*s*s))
    positive = pair_second/(4*Q(333,106)**2) * (
        Q(1203,1000)*mass + Q(340,27)*Q(1038,1000)*second)

    # On the principal half-period sin²(sqrt(x)) lies above its chord.
    # This integrates the increasing flank all the way from the Taylor cutoff.
    angle = min(Q(333,212),t*distance/2)
    sine = angle*(1-angle*angle/6)
    longest = Q(22,7)/distance
    principal = ZERO
    if longest > t:
        bottom = sine*sine
        slope = (1-bottom)/(longest*longest-t*t)
        principal = decay(N,alpha*bottom)*tail_factor(N*alpha*slope*t*t)/(2*t*t)
    return positive + principal


@lru_cache(maxsize=4096)
def first_arc(N, fourth, end):
    """Fourth-moment bound up to the first possible full period, integrated in u."""
    K = fourth + 3
    root_low, root_high = sqrt_down(K), sqrt_up(K)
    pi_low = Q(333, 106)
    if end * root_high >= 2*pi_low:
        return None
    start = TAYLOR_CUTOFF
    total = ZERO
    for j in range(24):
        lo = start + (end-start)*j/24
        hi = start + (end-start)*(j+1)/24
        # Fold the angle back into [0, pi/2] and bound its sine from below.
        x = max(ZERO, min(lo*root_low/2, pi_low-hi*root_high/2, pi_low/2))
        sine = x * (1-x**2/6+x**4/120-x**6/5040)
        loss = 4*sine**2/K
        rate = loss/2 + loss**2/4
        total += decay(N, rate) * (1/lo**2-1/hi**2)/2
    return up(total, 10**9)


@lru_cache(maxsize=24576)
def whole_periods(N,alpha,pair_second,distance,M):
    t = TAYLOR_CUTOFF
    gaussian = decay(N,t*t/2)*(tail_factor(N*t*t/2)/(2*t*t)+sqrt_up(M-1)/(6*t))
    best = periods_from(N,alpha,pair_second,distance,M,t)
    for end in (Q(3,2), Q(2), Q(5,2)):
        middle = first_arc(N, up(M,16), end)
        if middle is not None:
            tail = periods_from(N,alpha,pair_second,distance,M,end)
            best = min(best, middle+up(tail,10**9))
    return up(best,10**9) + gaussian


@lru_cache(maxsize=2048)
def unconditional(N,M):
    """Apply Cantelli to the squared distance between two independent copies."""
    variance = 2*M+2
    d = SEPARATION_EVENT
    slack = 2-d*d
    probability = slack**2/(slack**2+variance)
    return whole_periods(N,probability,2+variance/slack,d,M)
