"""Use one defect budget for displacement and the two conditional variances."""
from dataclasses import dataclass
from budget import linear_coefficient

from exact import (EmptyCell, HALF, Interval, ONE, Q, SIGMA_LO, SIGMA_HI, ZERO,
                   bernoulli_variance, divided_difference, down, sqrt_down,
                   sqrt_up, support_roots, up)


@dataclass(frozen=True)
class VarianceBudget:
    cap: Q
    positive_price: Q
    negative_price: Q
    remaining: Q

    def price(self, positive, negative):
        """Bound a linear combination by its largest coefficient per unit cost."""
        return self.remaining * max(ZERO, positive/self.positive_price,
                                    negative/self.negative_price)


@dataclass(frozen=True)
class Cluster:
    p: Interval
    left: Q                    # lower bound on the magnitude of the inner left endpoint
    right: Q
    left_mean: Interval        # magnitude of the conditional mean
    right_mean: Interval
    first: Interval            # E X_+ = E X_-
    binary_cost: Q
    variance: VarianceBudget
    inward: Q                  # unit is the distance between conditional means
    outer_mass: Q              # probability the rounded point misses the central gap


def displacement_price(movement, probability, outward, cubic):
    """Cost per unit sign variance from the inward displacement and the cubic residual.

    With inward distance a and conditional variance s, the tilted
    Cauchy--Schwarz inequality pays cubic * s/a per unit variance;
    movement pays movement * a/(probability*s). Their sum has one minimum.
    """
    if outward < 0:
        raise EmptyCell
    if outward == 0:
        return ZERO  # a one-point conditional law has zero variance
    k = movement/probability
    if cubic*outward*outward <= k:
        return k/outward + cubic*outward
    return 2*sqrt_down(k*cubic)


def acquire(p,theta,defect,seed,rho_lower,gamma_upper,previous=None,radii=None):
    """Intersect the known geometry with successive consequences of the budget."""
    v = bernoulli_variance(p)
    m_upper = min(sqrt_up(v.hi),seed.mean.hi)
    compulsory = max((SIGMA_LO-1)*rho_lower,SIGMA_LO*rho_lower-gamma_upper)
    beta = Interval(1-2*p.hi-2*(1-p.hi)*theta,1-2*p.lo+2*p.lo*theta).intersect(seed.beta)
    left,right = support_roots(m_upper,beta,compulsory,defect)
    left,right = max(left,seed.left),max(right,seed.right)
    if previous:
        left,right = max(left,previous.left),max(right,previous.right)
    if min(left,right) <= 0:
        raise ValueError("the seed has not established a central gap")

    left_max = sqrt_up(p.hi/(1-p.hi))
    right_max = sqrt_up((1-p.lo)/p.lo)
    distance = max(ZERO,(4-SIGMA_HI)/2-p.hi,p.lo-(4-SIGMA_LO)/2)
    for _ in range(9):
        if left > left_max or right > right_max:
            raise EmptyCell
        m_lower = max(sqrt_down((1-theta)*v.lo),seed.mean.lo)
        if m_lower > m_upper:
            raise EmptyCell
        a = sqrt_down((1-theta)*p.lo/(1-p.lo))
        b = sqrt_down((1-theta)*(1-p.hi)/p.hi)
        # (1-theta)^(3/2) >= 1 - 3 theta/2. Keep the constant
        # Bernoulli cost and charge the linear correction to both variances.
        raw_pos = (SIGMA_LO-1)*(right+2*b)+6*right
        raw_neg = (SIGMA_LO+1)*(left+2*a)+6*left
        # A smaller Bernoulli lower bound also holds. This choice keeps
        # both linear costs positive even far from the extremal law.
        binary = min((6+2*SIGMA_LO)*distance**2/sqrt_up(v.hi),min(raw_pos,raw_neg)/3)
        base_pos, base_neg = raw_pos - 3*binary/2, raw_neg - 3*binary/2
        if min(base_pos, base_neg) <= 0:
            raise ValueError("the variance costs must be positive")
        remaining = defect-binary
        if remaining < 0:
            raise EmptyCell
        width = left+right
        shift = remaining/(6*m_lower*width)
        # The chord bound J <= rho + 2m gives D >= sigma*rho - gamma - 6m.
        if defect < SIGMA_LO*rho_lower-gamma_upper-6*m_upper:
            raise EmptyCell
        pos, neg = base_pos, base_neg
        if radii is not None:
            minus_radius, plus_radius = radii
            movement = 6*m_lower*width
            pos += displacement_price(movement,p.hi,plus_radius-b,SIGMA_LO-1)
            neg += displacement_price(movement,1-p.lo,minus_radius-a,SIGMA_LO+1)
        new_cap = remaining/min(pos,neg)
        left,right = max(left,down(a-shift)),max(right,down(b-shift))
        theta = min(theta,up(new_cap))
    if left > left_max or right > right_max:
        raise EmptyCell
    budget = VarianceBudget(theta,pos,neg,remaining)
    width = left+right
    inward = remaining/(6*(1-theta)*width)
    # This separate estimate still uses both movement and variance at once.
    outer = min(ONE,1-m_lower*width,remaining/min(6*width,base_pos,base_neg))
    if outer < 0:
        raise EmptyCell
    return Cluster(p,left,right,Interval(a,left_max),Interval(b,right_max),
                   Interval(m_lower,m_upper),binary,budget,inward,outer)


def half_power(x,j):
    term = x**(j//2)
    if j%2 == 0:
        return Interval(term,term)
    return Interval(term*sqrt_down(x),term*sqrt_up(x))


def binary_moment(p,j,signed):
    def at(x):
        q = 1-x
        pos,neg = half_power(q/x,j),half_power(x/q,j)
        if signed:
            return Interval(x*pos.lo-q*neg.hi,x*pos.hi-q*neg.lo)
        return Interval(x*pos.lo+q*neg.lo,x*pos.hi+q*neg.hi)
    values = [at(x) for x in p]
    if p.lo <= HALF <= p.hi:
        values.append(at(HALF))
    return Interval(min(x.lo for x in values),max(x.hi for x in values))


def moment(cluster,j,radius,signed=False):
    """Enclose the signed or absolute j-th moment via conditional centering."""
    base = binary_moment(cluster.p,j,signed)
    t = cluster.variance.cap
    power = Q(j,2)
    # A tangent and a chord enclose (1-theta)^(j/2) for 0 <= theta <= t.
    chord = (1-half_power(1-t,j).hi)/t if t else power
    al,au = cluster.left_mean
    bl,bu = cluster.right_mean
    pl = divided_difference(j-2,cluster.right,bl,bl)
    rm,rp = radius if isinstance(radius,tuple) else (radius,radius)
    ph = divided_difference(j-2,bu,bu,rp)
    nl = divided_difference(j-2,cluster.left,al,al)
    nh = divided_difference(j-2,au,au,rm)
    if signed:
        nl,nh = -nh,-nl
    low_rate = min(power*base.hi,chord*base.hi)
    high_rate = max(power*base.lo,chord*base.lo)
    top = base.hi+cluster.variance.price(ph-low_rate,nh-low_rate)
    bottom = base.lo-cluster.variance.price(high_rate-pl,high_rate-nl)
    return Interval(bottom,top)


@dataclass(frozen=True)
class Law:
    rho: Interval
    beta: Interval
    gamma: Interval
    fourth: Q
    linear: Interval
    omega: Interval


def enclose_law(cluster,radius,defect,rho_upper,beta_abs,seed):
    rm,rp = radius if isinstance(radius,tuple) else (radius,radius)
    outer_radius = max(rm,rp)
    rho = moment(cluster,3,radius).intersect(Interval(seed.rho.lo,rho_upper))
    beta = moment(cluster,2,radius,True).intersect(seed.beta).intersect(Interval(-beta_abs,beta_abs))
    M = min(moment(cluster,4,radius).hi,outer_radius*rho.hi,seed.fourth)
    if M < 1:
        raise EmptyCell
    pearson = min(rho.hi,sqrt_up(M-1))
    gamma = moment(cluster,3,radius,True).intersect(seed.gamma).intersect(
        Interval(max(-pearson,SIGMA_LO*rho.lo-6*cluster.first.hi-defect),pearson))
    linear = seed.linear.intersect(linear_coefficient(rho,beta,gamma,M))
    # The upper endpoint of the central gap has mass at least 1-e after rounding.
    e = cluster.outer_mass
    mean_lower = ((3+SIGMA_LO)*rho.lo+2*gamma.lo-defect)/6
    low = max(max(ZERO,mean_lower)**2,
              (1-e)*cluster.right**2+e*min(cluster.left,cluster.right)**2)
    bmax = min(rp,cluster.right_mean.hi)
    high = min(4*M/3,bmax**2+e*(outer_radius**2-bmax**2))
    return Law(rho,beta,gamma,M,linear,Interval((low-1)/2,(high-1)/2))
