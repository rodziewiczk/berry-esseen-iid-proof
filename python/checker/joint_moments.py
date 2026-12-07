"""Use the measured moments of the law to cut the two-cluster variance simplex."""
from functools import lru_cache
from itertools import product

from exact import InsufficientBounds, Interval, Q, bernoulli_variance, sqrt_down, sqrt_up
from bernstein import lower_bound


def moment_inequalities(n, p, variances, moments):
    """Linear necessary conditions on (lambda_0, lambda_1, eta_0, eta_1).

    Here eta_j is lambda_j times the variance-weighted conditional skew.
    Each returned tuple represents a constant plus four linear terms >= 0.
    """
    lo, hi = p
    v = bernoulli_variance(p)
    roots = Interval(sqrt_down(v.lo), sqrt_up(v.hi+max(variances)/n))
    signed_binary = v.product(Interval(1-2*hi, 1-2*lo))
    absolute_binary = Interval(v.lo*(1-2*v.lo), v.hi*(1-2*v.hi))
    variance_power = Interval(v.lo*sqrt_down(v.lo), v.hi*sqrt_up(v.hi))
    one = Interval(Q(1), Q(1))
    formulae = (
        (absolute_binary, Interval(3*lo,3*hi), Interval(3*(1-hi),3*(1-lo)), -1, 1),
        (signed_binary, Interval(Q(-1),Q(-1)), one, 0, 0),
        (signed_binary, Interval(-3*hi,-3*lo), Interval(3*(1-hi),3*(1-lo)), 1, 1),
    )
    for j, (moment, formula) in enumerate(zip(moments, formulae)):
        base, left, right, skew_left, skew_right = formula
        if j == 1:  # beta is normalized by w, the other moments by w^(3/2).
            target, rate = moment.product(v), moment
        else:
            target = moment.product(variance_power)
            derivative = moment.product(roots)
            rate = Interval(3*derivative.lo/2, 3*derivative.hi/2)
        yield (n*(base.hi-target.lo), left.hi-rate.lo, right.hi-rate.lo, skew_left, skew_right)
        yield (n*(target.hi-base.lo), rate.hi-left.lo, rate.hi-right.lo, -skew_left, -skew_right)


def intersect_simplex(corners, inequalities):
    """Intersect a simplex with closed half-spaces, in barycentric coordinates.

    Every new vertex lies on an old edge. In dimension four its endpoints
    share at least three bounding hyperplanes. Testing extra pairs is harmless.
    Barycentric coordinates keep the five original vertices distinct even if
    their moment images coincide.
    """
    dimension = len(corners)-1
    unit_vectors = [tuple(Q(i==j) for j in range(len(corners))) for i in range(len(corners))]
    points = {point: frozenset(set(range(len(corners)))-{j}) for j,point in enumerate(unit_vectors)}
    for facet, (intercept,*slope) in enumerate(inequalities, len(corners)):
        at_corner = tuple(intercept+sum(a*b for a,b in zip(slope,x)) for x in corners)
        values = {x:sum(w*y for w,y in zip(x,at_corner)) for x in points}
        kept = {x:(faces | {facet} if values[x]==0 else faces)
                for x,faces in points.items() if values[x]>=0}
        inside = [x for x in kept if values[x]>0]
        outside = [x for x in points if values[x]<0]
        for x,y in product(inside,outside):
            common = points[x] & points[y]
            if len(common) < dimension-1:
                continue
            fraction = values[x]/(values[x]-values[y])
            cut = tuple(a+fraction*(b-a) for a,b in zip(x,y))
            kept[cut] = kept.get(cut,frozenset()) | common | {facet}
        points = kept
    return tuple(tuple(sum(w*x[j] for w,x in zip(weights,corners)) for j in range(dimension))
                 for weights in points)


@lru_cache(maxsize=16384)
def moment_vertices(n, p, separation, left, right, caps, moments):
    low, high = caps
    z = Q(0)
    corners = ((z,z,z,z), (low,z,-low*left,z), (low,z,low*(1-separation),z),
               (z,high,z,high*(separation-1)), (z,high,z,high*right))
    return intersect_simplex(corners, moment_inequalities(n,p,caps,moments))


def trial_costs(n, box, delta, displacement, mass, points):
    """Variance, third moment, fourth-moment upper bound and signed price per vertex."""
    p = Interval(box.p_low,box.p_high)
    v = bernoulli_variance(p)
    wh = v.hi+box.noise/n
    normal = Q('.39895')*max(0,displacement.hi)/(2*v.lo*sqrt_down(v.lo))
    if displacement.hi < 0:
        density = Q('.39894')*max(0,1-displacement.absolute().hi**2/(2*n*v.lo))
        normal = density*displacement.hi/(2*wh*sqrt_up(wh))
    scale_low = Q('.40972')/(wh*sqrt_up(wh))
    scale_high = Q('.40974')/(v.lo*sqrt_down(v.lo))
    loss = 3*(1-2*v.lo)/2 + 3*(1-2*v.lo)*box.noise/(8*n*v.lo)
    # omega_0 = 1-delta/(nq), omega_1 = 1+delta/(np).
    weights0 = delta.product(Interval(1/(n*(1-p.lo)),1/(n*(1-p.hi))))
    weights1 = delta.product(Interval(1/(n*p.hi),1/(n*p.lo)))
    c = box.separation
    L, H = -box.outward_left, 1-c
    T, V = c-1, box.outward_right
    for v0,v1,e0,e1 in points:
        amount = v0+v1
        cube = 3*p.lo*v0+3*(1-p.hi)*v1-e0+e1-loss*amount
        numerator = normal*amount-min(scale_low*cube,scale_high*cube)
        price = numerator/(n*(mass.lo if numerator>=0 else mass.hi))
        for x,y in product(weights0,weights1):
            o0,o1 = 1-x,1+y
            if min(o0,o1)<=0:
                raise InsufficientBounds("the conditional count weights must be positive")
            t = (o0*v0+o1*v1)/c**2
            skew = (o0*e0+o1*e1)/c**3
            fourth = (3*(1-Q(1,n))*t**2
                      + (o0*((L+H)*e0-L*H*v0)+o1*((T+V)*e1-T*V*v1))/c**4)
            yield amount,price,t,skew,fourth


def compare_joint(n, box, delta, displacement, mass, gain, y0, y1, profiles):
    p = Interval(box.p_low,box.p_high)
    caps = (box.lower_noise,box.upper_noise)
    points = moment_vertices(n,p,box.separation,box.outward_left,box.outward_right,caps,box.moments)
    if not points:
        return "incompatible moments", None
    try:
        costs = tuple(trial_costs(n,box,delta,displacement,mass,points))
    except InsufficientBounds:
        return None
    for name,(a,b,c,d,e) in profiles:
        if e < 0:
            continue
        minimum = None
        for amount,price,t,skew,fourth in costs:
            difference = (gain[0]-a-c*t-d*skew-e*fourth-price,
                          gain[1]-b-3*d*t-4*e*skew, gain[2]-c-6*e*t, -d, -e)
            surplus = lower_bound(difference,y0,y1)
            if surplus<0 or (amount and surplus<=amount/10000):
                break
            if amount:
                margin = surplus/amount
                minimum = margin if minimum is None else min(minimum,margin)
        else:
            return "joint moments: "+name, minimum
    return None
