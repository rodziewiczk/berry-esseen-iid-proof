"""Use the derivative and value of Gaussian contact to exclude a support ray."""
from exact import Q, PHI_HI, score_upper, sqrt_down, sqrt_up, up


def ray_excluded(u, positive, rho, beta, floor, H=None, *, use_heat_bound=False):
    """beta bounds the signed moment from above on the right, below on the left."""
    v = floor - 1
    root = sqrt_down(Q(v))
    scale = sqrt_up(Q(floor, v))
    b = beta if positive else -beta

    moment_derivative = -3 + 3*rho/u + 3*b/u**2
    if moment_derivative >= 0 or rho*u + 2*b < 0:
        return False
    # n*(sqrt(n/(n-1))-1) <= floor/(2*(floor-1)).
    dilation = Q(floor, 2*v) / u**2
    derivative = PHI_HI*(Q(1, 2) + dilation/2 if positive else Q(1, 4) + dilation)
    if derivative + Q(".4095")*moment_derivative >= 0:
        return False

    cubic = (u**3-3*u)/6
    if not positive:
        cubic = -cubic
    fourth = abs(u**4-6*u*u+3)/(24*root)
    leading = max(PHI_HI*cubic, -PHI_HI*cubic/2)
    next_term = Q(".64")*fourth
    if H is not None:
        z = H/root
        if z < 1 and cubic < 0:
            leading = cubic*(1-z*z)*Q(".3988")*(1-z*z/2)
        next_term = min(next_term, 3*PHI_HI*z*fourth)
    remainder = Q("1.2")*(u**5+15*u)/(120*v) + Q("2.55")*(3*u*u-2)/(48*v*root)
    gaussian = leading + next_term + remainder
    scale_error = (2*scale+1)*(scale-1)/(2*(scale+1))
    moment = -u**3 + 3*rho*u*u/2 + 3*b*u + rho*scale_error
    gaussian = max(gaussian, scale**3*gaussian)
    if use_heat_bound and floor >= 10:
        # Gaussian contact along the heat equation path, uniformly in H (Appendix F).
        A, B = abs(u**3-3*u)/2, abs(u*u-1)/2
        if 0 < A and B <= A:
            heat_bound = PHI_HI*A/3 * (1+(4+6*(B/A)**2)/(5*floor))
            gaussian = min(gaussian, heat_bound)
    return gaussian + max(Q(".4095")*moment, score_upper(floor)*moment) < 0


def shrink_ray(previous, lowest, rho, beta, positive, floor, H, iterations=10, *, use_heat_bound=False):
    """The returned radius is either inherited or directly certified."""
    high = previous
    if high <= lowest:
        return high
    if ray_excluded(lowest,positive,rho,beta,floor,H,use_heat_bound=use_heat_bound):
        return lowest
    low = lowest
    for _ in range(iterations):
        mid = (low+high)/2
        if ray_excluded(mid,positive,rho,beta,floor,H,use_heat_bound=use_heat_bound):
            high = mid
        else:
            low = mid
    return min(previous,up(high,10**5))
