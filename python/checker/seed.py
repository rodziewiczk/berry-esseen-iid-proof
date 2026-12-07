"""Starting cover in absolute moment, signed second moment and skewness."""
from dataclasses import dataclass
from functools import lru_cache

from budget import Bounds, conserve, linear_coefficient
from exact import (EmptyCell, HALF, Interval, ONE, Q, SIGMA_LO,
                   ZERO, bernoulli_variance, sqrt_down, sqrt_up, support_roots, up)
from fourier import gaussian_low, unconditional, whole_periods
from contact import shrink_ray


MAX_RHO = Q(".3031")*Q(".646")/(Q(".4095")-Q(".3031"))


class UnresolvedGap(ValueError):
    """The present moment enclosure does not yet separate the two clusters."""


def cs_price(numerator,denominator):
    """Lower bound for a squared nonnegative quantity divided by a mass."""
    if denominator < 0 or (denominator == 0 and numerator > 0):
        raise EmptyCell
    return max(ZERO,numerator)**2/denominator if denominator else ZERO


@dataclass(frozen=True)
class SignedSide:
    second: Interval
    third: Interval
    fourth: Interval
    min_mass: Q
    fourth_correction: Q

    @classmethod
    def enclose(cls,m,a,b,R):
        # Cauchy--Schwarz for the positive measure x(R-x) dP on one sign.
        w = m.lo**2/a.hi
        c4 = cs_price(R*a.lo-b.hi,R*m.hi-a.lo)
        fourth = Interval(b.lo**2/a.hi,R*b.hi-c4)
        return cls(a,b,fourth,w,c4)


@dataclass(frozen=True)
class Seed:
    rho: Interval
    beta: Interval
    gamma: Interval
    mean: Interval
    fourth: Q
    linear: Interval
    left: Q
    right: Q
    theta: Q
    bounds: Bounds


def signed_boxes(radius, max_rho=MAX_RHO, subdivisions=(24, 32, 14)):
    """Every admissible triple belongs to one of these closed boxes."""
    nr, nb, ng = subdivisions
    for rho in Interval(ONE, max_rho).split(nr):
        fourth = radius*rho.hi
        g = min(sqrt_up(fourth-1),rho.hi)
        bmax = sqrt_up((rho.hi*sqrt_up(rho.hi**2+8)-rho.hi**2-2)/2)
        for beta in Interval(-bmax,bmax).split(nb):
            lo = max(-g,sqrt_down((1+beta.lo)**3/(1-beta.lo))-rho.hi)
            hi = min(g,rho.hi-sqrt_down((1-beta.hi)**3/(1+beta.hi)))
            if lo <= hi:
                for gamma in Interval(lo,hi).split(ng):
                    yield rho,beta,gamma


def start_cell(r,b,g,R, radii=None, *, use_sign_moments=False):
    positive = Interval((1+b.lo)/2,(1+b.hi)/2)
    negative = Interval((1-b.hi)/2,(1-b.lo)/2)
    bp = Interval(max(ZERO,(r.lo+g.lo)/2),(r.hi+g.hi)/2)
    bm = Interval(max(ZERO,(r.lo-g.hi)/2),(r.hi-g.lo)/2)
    if min(bp.hi,bm.hi) <= 0:
        raise EmptyCell
    bmin = b.absolute().lo
    mlo = max((1+bmin*bmin)/(2*r.hi),positive.lo**2/bp.hi,negative.lo**2/bm.hi)
    mhi = sqrt_up(1-bmin*bmin)/2
    m = Interval(mlo,mhi)
    rm,rp = (R,R) if radii is None else radii
    plus,minus = SignedSide.enclose(m,positive,bp,rp),SignedSide.enclose(m,negative,bm,rm)
    p = Interval(plus.min_mass,1-minus.min_mass)
    var = bernoulli_variance(p)
    if m.lo*m.lo > var.hi:
        raise EmptyCell
    M = min(R*r.hi,rp*bp.hi+rm*bm.hi) - plus.fourth_correction - minus.fourth_correction
    minimum = max(r.lo**2,plus.fourth.lo+minus.fourth.lo,
                  1+g.absolute().lo**2)
    if minimum > M:
        raise EmptyCell
    linear = linear_coefficient(r,b,g,M)
    if use_sign_moments:
        # K1 = E[X_+^4] - E[X_-^4] - 3 beta - (3/2) rho gamma.
        mixed = r.product(g)
        direct = Interval(plus.fourth.lo - minus.fourth.hi - 3*b.hi - 3*mixed.hi/2,
                          plus.fourth.hi - minus.fourth.lo - 3*b.lo - 3*mixed.lo/2)
        linear = linear.intersect(direct)
    return m,plus,minus,p,M,linear


@lru_cache(maxsize=16384)
def initial_radii(N,R,r,blo,bhi,use_heat_bound=False):
    return (shrink_ray(R,Q(5,4),r,blo,False,N,None,6,use_heat_bound=use_heat_bound),
            shrink_ray(R,Q(5,4),r,bhi,True,N,None,6,use_heat_bound=use_heat_bound))


def project(N,R,r,b,g, *, use_measured_moments=False, use_heat_bound=False, fixed_rounded_mean=False):
    rm,rp = initial_radii(N,R,r.hi,b.lo,b.hi,use_heat_bound)
    R = max(rm,rp)
    m,plus,minus,p0,M,linear = start_cell(r,b,g,R,(rm,rp),use_sign_moments=use_measured_moments)
    base = max(SIGMA_LO*r.lo-g.hi,(SIGMA_LO-1)*plus.third.lo+(SIGMA_LO+1)*minus.third.lo)
    var = bernoulli_variance(p0)
    compulsory = max(ZERO,base-6*m.hi*min(ONE,m.hi*m.hi/var.lo))
    low = gaussian_low(N,R,M,*g.absolute())
    broad = unconditional(N,up(M,40))
    bounds = None
    for _ in range(8):
        p = p0
        left = right = ZERO
        Ulo,Uhi = -HALF,2*M/3-HALF
        high = broad
        if bounds:
            ey = ((3+SIGMA_LO)*r.lo+2*g.lo-bounds.defect)/6
            Ulo = max(Ulo,(max(ZERO,ey)**2-1)/2)
            left,right = support_roots(m.hi,b,base,bounds.defect)
            if min(left,right) > 0:
                au = min(rm,minus.second.hi/m.lo,m.hi/(1-p.hi))
                bu = min(rp,plus.second.hi/m.lo,m.hi/p.lo)
                if left > au or right > bu:
                    raise EmptyCell
                p = p.intersect(Interval(1-m.hi/left,m.hi/right))
                var = bernoulli_variance(p)
                center = m.lo*(left+right)
                if center > 1:
                    raise EmptyCell
                bu = min(bu,m.hi/p.lo)
                Ulo = max(Ulo,(center*right**2+(1-center)*min(left,right)**2-1)/2)
                Uhi = min(Uhi,(center*bu**2+(1-center)*R**2-1)/2)
                width = left+right
                high = min(high,whole_periods(N,2*var.lo,1/var.lo,width,M))
        bounds = conserve(N,r,b,g,linear,Interval(Ulo,Uhi),low,high,bounds,compulsory,
                          use_affine_score=use_measured_moments, fixed_rounded_mean=fixed_rounded_mean)
    if min(left,right) <= 0:
        raise UnresolvedGap("initial cover did not find a gap")
    return p,Seed(r,b,g,m,M,linear,left,right,ONE,bounds)


def hull(sources,p):
    """Forget correlations only in the safe direction, within one p strip."""
    def interval(name):
        values = [getattr(row,name) for row in sources]
        return Interval(min(x.lo for x in values),max(x.hi for x in values))
    rho,beta,gamma,mean,linear = (interval(k) for k in ("rho","beta","gamma","mean","linear"))
    variance = bernoulli_variance(p)
    theta = max(1-row.mean.lo**2/variance.hi for row in sources)
    bounds = Bounds(*(max(getattr(s.bounds,k) for s in sources) for k in ("defect","minus","plus")))
    return Seed(rho,beta,gamma,mean,max(s.fourth for s in sources),
                linear,min(s.left for s in sources),min(s.right for s in sources),theta,bounds)
