"""Outward rational arithmetic and closed intervals for proof enclosures."""
from dataclasses import dataclass
from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import isqrt

Q = Fraction
ZERO, HALF, ONE = Q(0), Q(1, 2), Q(1)
SIGMA_LO, SIGMA_HI = Q("3.162277660"), Q("3.162277661")
PHI_LO, PHI_HI = Q(".39894"), Q(".39895")


@lru_cache(maxsize=32)
def score_upper(floor):
    """One-step normal smoothing from the predecessor, for every n >= floor."""
    if floor < 2:
        raise ValueError("the predecessor must be positive")
    cap = Q(".40974")
    s = sqrt_up(Q(floor, floor-1))
    # C_E/(sqrt(n/(n-1))+1) <= C_E/2.
    displacement = Q(floor,floor-1)*(cap/2 + s/15 + 2*s/(25*sqrt_down(Q(floor-1))))
    return up(cap + displacement/floor,10**7)
ROOT_SCALE = 10**10


class EmptyCell(Exception):
    """Two proved enclosures for the same actual quantity are disjoint."""


class InsufficientBounds(ValueError):
    """The current enclosures do not certify the proposed inequality."""


def require(condition, reason):
    if not condition:
        raise InsufficientBounds(reason)


def down(x, scale=10**8):
    return Q(x.numerator * scale // x.denominator, scale)


def up(x, scale=10**8):
    return -down(-x, scale)


def sqrt_down(x):
    if x < 0:
        raise ValueError("square root of a negative number")
    return Q(isqrt(x.numerator * ROOT_SCALE**2 // x.denominator), ROOT_SCALE)


def sqrt_up(x):
    return sqrt_down(x) + Q(1, ROOT_SCALE)


@dataclass(frozen=True)
class Interval:
    lo: Q
    hi: Q

    def __post_init__(self):
        if self.lo > self.hi:
            raise EmptyCell

    def __iter__(self):
        return iter((self.lo, self.hi))

    def intersect(self, other):
        return Interval(max(self.lo, other.lo), min(self.hi, other.hi))

    def split(self, count):
        width = (self.hi - self.lo) / count
        for i in range(count):
            yield Interval(self.lo + i*width, self.lo + (i+1)*width)

    def absolute(self):
        return Interval(max(ZERO, self.lo, -self.hi), max(abs(self.lo), abs(self.hi)))

    def product(self, other):
        values = [x*y for x,y in product(self, other)]
        return Interval(min(values), max(values))


def bernoulli_variance(p):
    values = [x*(1-x) for x in p]
    top = HALF**2 if p.lo <= HALF <= p.hi else max(values)
    return Interval(min(values), top)


def contact_cubic(rho, beta_abs):
    """Upper bound for max_y (3 beta y + 3 rho y²/2 - |y|³) - rho/2."""
    xi = (rho + sqrt_up(rho**2 + 4*beta_abs)) / 2
    return xi**2 * (2*xi - 3*rho/2) - rho/2


def support_roots(mean_upper, beta, compulsory, defect):
    """Lower radii on the two sides of the forbidden support interval."""
    gap = compulsory - defect
    if gap <= 0:
        return ZERO, ZERO

    def positive_root(b):
        radical = sqrt_down(b*b + Q(2, 3)*mean_upper*gap)
        return max(ZERO, (b + radical) / (2*mean_upper))

    return positive_root(-beta.hi), positive_root(beta.lo)


def divided_difference(degree, x, y, z):
    """Second divided difference of t^(degree+2); repeated nodes are allowed."""
    return sum((x**i * y**j * z**(degree-i-j)
                for i in range(degree+1) for j in range(degree-i+1)), ZERO)
