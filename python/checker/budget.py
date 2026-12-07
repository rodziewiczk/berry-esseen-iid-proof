"""Use the conservation identity before maximizing over the threshold."""
from dataclasses import dataclass
from itertools import product

from exact import EmptyCell, InsufficientBounds, Interval, Q, SIGMA_HI, ZERO, contact_cubic, score_upper, sqrt_down, sqrt_up, up


@dataclass(frozen=True)
class Bounds:
    defect: Q
    minus: Q
    plus: Q


def linear_coefficient(rho, beta, gamma, fourth):
    """Enclose K1 by Cauchy--Schwarz on the two centered regression errors."""
    u = fourth - 1 - gamma.absolute().lo**2
    v = fourth - rho.lo**2 - beta.absolute().lo**2
    if min(u, v) < 0:
        raise EmptyCell
    error = sqrt_up(u*v)
    mixed = rho.product(gamma)
    return Interval(-2*beta.hi-mixed.hi/2-error, -2*beta.lo-mixed.lo/2+error)


def nonnegative_part(intercept, slope, curvature, lo, hi=None):
    """Enclose the nonnegative part of a concave quadratic and its peak on [lo, hi]."""
    discriminant = slope**2 + 4*curvature*intercept
    if discriminant < 0:
        return None
    radical = sqrt_up(discriminant)
    left = max(lo,(slope-radical)/(2*curvature))
    right = (slope+radical)/(2*curvature)
    if hi is not None:
        right = min(hi,right)
    if left > right:
        return None
    vertex = min(right,max(left,slope/(2*curvature)))
    peak = intercept+vertex*(slope-curvature*vertex)
    return (left,right,peak) if peak >= 0 else None


def threshold_ranges(intercept, slopes, curvature, domains):
    """Signed intervals for H where a corner quadratic is nonnegative, with its peak."""
    for sign, slope, domain in zip((1, -1), slopes, domains):
        part = nonnegative_part(intercept, slope, curvature, *domain)
        if part is not None:
            left, right, peak = part
            yield (left, right, peak) if sign == 1 else (-right, -left, peak)


def rounded_cubic(rho, beta, gamma):
    """Upper bound for E[g(Y)] - rho/2 + beta*D/2, using the mean of Y.

    The even part of g has maximum rho^3/2. Its linear part is priced
    by 6*E[Y] = (3+sqrt(10))*rho + 2*gamma - D.
    """
    mean_term = (3 + SIGMA_HI)*rho + 2*gamma.hi
    return (rho**3 - rho + max(beta.lo*mean_term, beta.hi*mean_term)) / 2


def conserve(N,rho,beta,gamma,linear,omega,low,high,prior,compulsory, *,
             use_affine_score=False, fixed_rounded_mean=False):
    """Return n*D <= N*defect and -minus <= H <= plus for every n >= N.

    The three low-frequency numbers and the high-frequency number all refer
    to the same marginal. No positive raw or defect budget is presumed on
    the first call.
    """
    lc,lh,ls = low
    scale = Q(212,333)
    offset = scale*(lc+high+ls/sqrt_down(Q(N)))
    slope = scale*lh
    score_hi = score_upper(N)
    if use_affine_score:
        # The extremal score belongs to this very law. Apply the two affine
        # Berry--Esseen bounds at the smallest possible third absolute moment.
        score_hi = min(score_hi, Q('.3031')*(1+Q('.646')/rho.lo),
                       Q('.3322')*(1+Q('.429')/rho.lo))
    density_factor = ZERO
    if prior:
        density_factor = max(ZERO,1-max(prior.minus,prior.plus)**2/(2*N))
    phi = (Q(".3988")*density_factor,Q(".4"))

    positive = (max(ZERO,-prior.minus),prior.plus) if prior else (ZERO,None)
    negative = (max(ZERO,-prior.plus),prior.minus) if prior else (ZERO,None)
    ranges = []
    rounded_ranges = []
    use_mean = fixed_rounded_mean and prior is not None and beta.lo >= 0
    for C,r in product((Q(".4095"),score_hi),rho):
        intercept = offset+C*contact_cubic(r,beta.absolute().hi)
        signed = [C*k+v*u for k,v,u in product(linear,phi,omega)]
        bp,bm = max(signed)+slope,-min(signed)+slope
        price = C*r+min(v*gamma.lo for v in phi)/2
        if prior:
            coefficient = Q(".4095")*r - prior.defect/15
            price += (density_factor if coefficient >= 0 else 1)*coefficient/2
        if price <= 0:
            raise InsufficientBounds("nonpositive threshold curvature")
        slopes, domains = (bp, bm), (positive, negative)
        ranges.extend(threshold_ranges(intercept, slopes, price, domains))
        if use_mean:
            mean_intercept = offset + C*rounded_cubic(r, beta, gamma)
            rounded_ranges.extend(threshold_ranges(mean_intercept, slopes, price, domains))
    if not ranges:
        raise EmptyCell
    maximum = max(peak for _,_,peak in ranges)
    hm = -min(left for left,_,_ in ranges)
    hp = max(right for _,right,_ in ranges)
    if prior is None and maximum >= Q(".4095")*rho.lo*N:
        raise ValueError("the first contact estimate does not license removing the density factor")
    defect = up(Q(15000,997*N)*maximum,10**7)
    if prior:
        defect = min(defect,prior.defect)
    if use_mean:
        if not rounded_ranges:
            raise EmptyCell
        # Here n=N, so the variable bounded by 'defect' is D itself.
        # In a uniform tail the same variable bounds n*D/N.
        defect_price = Q(997,15000)*N + Q(".4095")*beta.lo/2
        defect = min(defect, up(max(peak for _,_,peak in rounded_ranges)/defect_price,10**7))
        hm = min(hm, -min(left for left,_,_ in rounded_ranges))
        hp = min(hp, max(right for _,right,_ in rounded_ranges))
        if -hm > hp:
            raise EmptyCell
    if compulsory > defect:
        raise EmptyCell
    return Bounds(defect,up(hm,10**7),up(hp,10**7))
