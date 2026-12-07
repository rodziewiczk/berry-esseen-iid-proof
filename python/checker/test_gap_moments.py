"""Exact finite-law and polynomial tests for the finite moment and gap lemmas."""
import unittest
from fractions import Fraction as Q
from itertools import product

from test_geometry import expect, laws


def gap(a,b,r):
    first=b**3/3+a*b*b/2-a**3/6
    second=b**4/4+a*b**3/3-a**4/12
    return r*first-second


def derivative(poly,x):
    # The five-point differentiation rule is exact through degree four.
    h=Q(1,11)
    return (poly(x-2*h)-8*poly(x-h)+8*poly(x+h)-poly(x+2*h))/(12*h)


class FiniteMoments(unittest.TestCase):
    def test_jensen_on_each_sign(self):
        for law in laws():
            rho=expect(law,lambda x: abs(x)**3)
            for sign in (-1,1):
                side={abs(x):w for x,w in law.items() if sign*x>0}
                m,a,b=(expect(side,lambda y:y**k) for k in (1,2,3))
                residual=b-rho*a
                cost=expect(side,lambda y:y**3*(y-rho)**2)
                self.assertGreaterEqual(cost,residual**2/m)
                self.assertGreaterEqual(cost,b*max(Q(0),b/a-rho)**2)

    def test_two_gap_derivatives_and_outer_bound(self):
        for a,b,r in product((Q(0),Q(1,3),Q(5,4),Q(2)),repeat=3):
            L=lambda t:r*t*t/2-t**3/3
            self.assertEqual(derivative(lambda t:gap(a,t,r),b),(a+b)*b*(r-b))
            self.assertEqual(derivative(lambda t:gap(t,b,r),a),L(b)-L(a))
            self.assertLessEqual(gap(a,b,r),gap(a,r,r))
            self.assertLessEqual(gap(a,r,r),gap(a+1,r,r))
            self.assertEqual(derivative(lambda t:gap(t,r,r),a),(r-a)**2*(r+2*a)/6)

