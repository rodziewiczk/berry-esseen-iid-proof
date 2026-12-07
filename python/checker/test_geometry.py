"""Independent finite-law checks of the identities used in the paper.

All moments, probabilities, gap sums and comparisons in this file are exact.
These examples are tests of the formulas. The continuum check is check.py.
"""
import unittest
from fractions import Fraction as Q
from itertools import product

from budget import Bounds
from clusters import acquire, displacement_price, enclose_law, moment
from exact import Interval, SIGMA_HI
from seed import Seed, start_cell


def binary(a):
    b = 1 / a
    return {-a: b / (a + b), b: a / (a + b)}


def laws():
    radii = [Q(1, 3), Q(1, 2), Q(3, 5), Q(2, 3), Q(3, 4),
             Q(1), Q(4, 3), Q(3, 2), Q(2), Q(3)]
    for a in radii:
        yield binary(a)
    for a, b, weight in product(radii[::2], radii[1::2],
                                (Q(1, 100), Q(1, 4), Q(3, 4), Q(99, 100))):
        x, y = binary(a), binary(b)
        yield {t: weight*x.get(t, 0) + (1-weight)*y.get(t, 0) for t in x.keys() | y.keys()}
    yield {Q(-2): Q(1, 8), Q(0): Q(3, 4), Q(2): Q(1, 8)}
    yield {Q(-2): Q(1, 6), Q(0): Q(1, 2), Q(1): Q(1, 3)}


def expect(law, f):
    return sum((w*f(x) for x, w in law.items()), Q(0))


def gaps(law):
    points = sorted(law)
    for left, right in zip(points, points[1:]):
        density = expect(law, lambda x: x if x >= right else 0)
        yield left, right, density


def positive_radical(a, b):
    """Decide a + sqrt(10)*b >= 0 by rational arithmetic."""
    if a >= 0:
        return b >= 0 or a*a >= 10*b*b
    return b > 0 and 10*b*b >= a*a


def point(x):
    return Interval(x, x)


class AtomicGeometry(unittest.TestCase):
    def test_rounded_mean_cubic_at_atomic_laws(self):
        from budget import rounded_cubic
        for law in laws():
            rho = expect(law,lambda x: abs(x)**3)
            beta = expect(law,lambda x: x*abs(x))
            if beta < 0:
                continue
            gamma = expect(law,lambda x: x**3)
            rounded = list(gaps(law))
            jump_sum = sum((b-a)**2*density for a,b,density in rounded)
            defect_upper = (3+SIGMA_HI)*rho-gamma-3*jump_sum
            def g(y):
                return 3*beta*y + 3*rho*y*y/2 - abs(y)**3
            integral = sum((b-a)*density*g(b) for a,b,density in rounded)
            lhs = integral-rho/2+beta*defect_upper/2
            upper = rounded_cubic(rho,point(beta),point(gamma))
            self.assertLessEqual(lhs,upper)
            if law == binary(Q(1)):
                self.assertEqual(lhs,upper)

    def test_signed_fourth_difference_on_standardized_atomic_laws(self):
        for law in laws():
            rho = expect(law, lambda x: abs(x)**3)
            beta = expect(law, lambda x: x*abs(x))
            gamma = expect(law, lambda x: x**3)
            exact = expect(law, lambda x: x*abs(x)**3) - 3*beta - 3*rho*gamma/2
            radii = (-min(law), max(law))
            *_, linear = start_cell(point(rho), point(beta), point(gamma), max(radii),
                                    radii, use_sign_moments=True)
            self.assertLessEqual(linear.lo, exact)
            self.assertLessEqual(exact, linear.hi)

    def test_inward_and_cubic_cost_for_one_side(self):
        samples = (
            {Q(-1): Q(2,3), Q(2): Q(1,3)},
            {Q(-2): Q(1,8), Q(0): Q(5,8), Q(1): Q(1,4)},
            {Q(0): Q(1)},
        )
        for centered, mass, movement, cubic in product(
                samples, (Q(1,5), Q(4,5)), (Q(1,3), Q(6)), (Q(2), Q(4))):
            self.assertEqual(expect(centered, lambda x: x), 0)
            inward, outward = -min(centered), max(centered)
            variance = expect(centered, lambda x: x*x)
            excess = expect(centered, lambda x: (x+inward)*x*x)
            self.assertGreaterEqual(inward*excess, variance**2)
            for upper in (outward, outward+2):
                price = displacement_price(movement, mass, upper, cubic)
                self.assertLessEqual(price*mass*variance, movement*inward+cubic*mass*excess)

    def test_support_at_moment_interfaces(self):
        from check import verify_rays
        from exact import InsufficientBounds
        verify_rays(26, Q(111, 100), Q(9, 4))
        verify_rays(26, Q(6, 5), Q(5, 2))
        with self.assertRaises(InsufficientBounds):
            verify_rays(26, Q(6, 5), Q(2))

    def test_cut_and_both_zero_bias_identifications(self):
        for law in laws():
            self.assertEqual(expect(law, lambda x: x), 0)
            self.assertEqual(expect(law, lambda x: x*x), 1)
            g = list(gaps(law))
            self.assertEqual(sum((b-a)*t for a, b, t in g), 1)
            J = sum((b-a)**2*t for a, b, t in g)
            rho = expect(law, lambda x: abs(x)**3)
            beta = expect(law, lambda x: x*abs(x))
            m = expect(law, lambda x: max(0, x))
            EY = sum((b-a)*b*t for a, b, t in g)
            self.assertEqual(2*EY, expect(law, lambda x: x**3) + J)
            for z in law:
                weighted_distance = sum((b-a)*(abs(a-z)+abs(b-z))*t for a, b, t in g)
                mixed = expect(law, lambda x: x*(x-z)*abs(x-z))
                end = rho - 2*beta*z + 2*m*z*z
                self.assertLessEqual(J, weighted_distance)
                self.assertEqual(weighted_distance, mixed)
                self.assertLessEqual(mixed, end)
                if len(law) == 2:
                    self.assertEqual(J, end)

    def test_scatter_and_inward_motion_have_one_price(self):
        for law in laws():
            if 0 in law:
                continue
            A = min(-x for x in law if x < 0)
            B = min(x for x in law if x > 0)
            p = expect(law, lambda x: int(x > 0))
            q = 1-p
            m = expect(law, lambda x: max(0, x))
            a, b = m/q, m/p
            rho = expect(law, lambda x: abs(x)**3)
            gam = expect(law, lambda x: x**3)
            J = sum((r-l)**2*t for l, r, t in gaps(law))
            outer = expect(law, lambda x: abs(x)*(abs(x)-(B if x > 0 else A))**2)
            self.assertLessEqual(J, m*(A+B)**2+outer)
            tp = expect(law, lambda x: (x-b)**2 if x > 0 else 0)
            tm = expect(law, lambda x: (x+a)**2 if x < 0 else 0)
            rho_v, gam_v = p*b**3+q*a**3, p*b**3-q*a**3
            # Compute the *difference* between D and the joint lower bound,
            # retaining even the nonnegative product dropped in the paper.
            geometry = 6*m*((A+B)*(a-A+b-B)+(a-A)*(b-B))
            radical = rho-rho_v-(B+2*b)*tp-(A+2*a)*tm
            rational = (3*(rho-rho_v) - (gam-gam_v) - 3*(J-m*(a+b)**2)
                        - geometry - (5*B-2*b)*tp - (7*A+2*a)*tm)
            self.assertTrue(positive_radical(rational, radical))
            if len(law) == 2:
                self.assertEqual((rational, radical), (0, 0))

    def test_signed_and_absolute_conditional_moments(self):
        tested = 0
        for law in laws():
            if 0 in law:
                continue
            p = expect(law, lambda x: int(x > 0))
            m = expect(law, lambda x: max(0, x))
            rho = expect(law, lambda x: abs(x)**3)
            beta = expect(law, lambda x: x*abs(x))
            gam = expect(law, lambda x: x**3)
            J = sum((r-l)**2*t for l, r, t in gaps(law))
            D = (3+SIGMA_HI)*rho-gam-3*J
            R = max(abs(x) for x in law)
            if D >= (SIGMA_HI-1)*rho - Q(1, 100):
                continue
            z, bp, bm, _, M, L = start_cell(point(rho), point(beta), point(gam), R)
            theta = 1-m*m/(p*(1-p))
            seed = Seed(point(rho), point(beta), point(gam), z, M, L,
                        Q(0), Q(0), theta, Bounds(D, Q(3), Q(3)))
            radii = (-min(law), max(law))
            geometry = acquire(point(p), theta, D, seed, rho, gam, radii=radii)
            mu_plus, mu_minus = m/p, m/(1-p)
            tp = expect(law, lambda x: (x-mu_plus)**2 if x>0 else 0)
            tm = expect(law, lambda x: (x+mu_minus)**2 if x<0 else 0)
            price = geometry.variance
            self.assertLessEqual(geometry.binary_cost+price.positive_price*tp+price.negative_price*tm,D)
            self.assertLessEqual(geometry.left, min(-x for x in law if x < 0))
            self.assertLessEqual(geometry.right, min(x for x in law if x > 0))
            for j, signed in product(range(2, 6), (False, True)):
                wanted = expect(law, lambda x: abs(x)**j * (-1 if signed and x < 0 else 1))
                got = moment(geometry, j, R, signed)
                self.assertLessEqual(got.lo, wanted)
                self.assertLessEqual(wanted, got.hi)
            enclosure = enclose_law(geometry, R, D, rho, abs(beta), seed)
            Y2 = sum((r-l)*r*r*t for l, r, t in gaps(law))
            self.assertLessEqual(enclosure.omega.lo, (Y2-1)/2)
            self.assertLessEqual((Y2-1)/2, enclosure.omega.hi)
            tested += 1
        self.assertGreater(tested, 20)

    def test_four_summands_quadratic_pricing_at_atoms_and_zero(self):
        for law in laws():
            m = expect(law, lambda x: max(0, x))
            a = expect(law, lambda x: max(-x, 0)**2)/m
            b = expect(law, lambda x: max(x, 0)**2)/m
            ref = {-a: m/a, b: m/b, Q(0): 1-m/a-m/b}
            self.assertGreaterEqual(ref[0], 0)
            def weight(x):
                c = b if x >= 0 else a
                return abs(x)*(abs(x)-c)**2
            excess = expect(law, lambda x: abs(x)**3)-expect(ref, lambda x: abs(x)**3)
            self.assertEqual(excess, expect(law, weight))
            for multiplier in (Q(-3, 5), Q(0), Q(7, 4)):
                def h(x):
                    y, c = abs(x), b if x >= 0 else a
                    return (1-y/c)**2 + (3 if x >= 0 else 2)*y + multiplier*y*(y-c)
                self.assertEqual(expect(law, h), expect(ref, h))
                for x in law:
                    if weight(x) == 0:
                        self.assertGreaterEqual(h(x), 0)
                        continue
                    y, c = abs(x), b if x >= 0 else a
                    expected = 1/(c*c*y)+(3 if x >= 0 else 2)/(y-c)**2+multiplier/(y-c)
                    self.assertEqual(h(x)/weight(x), expected)


if __name__ == "__main__":
    unittest.main()

