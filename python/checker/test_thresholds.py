"""Check threshold intersections and finite binomial surpluses at individual laws."""
from fractions import Fraction as Q
from itertools import product
from math import comb, erf, exp, pi, sqrt
import unittest

from budget import nonnegative_part
from fixed_jump import reference_value
from test_geometry import expect, laws


class ThresholdEnclosures(unittest.TestCase):
    def test_quadratic_on_a_closed_window(self):
        for a,b,c in product(range(-3,4),range(-3,4),range(1,4)):
            for left,right in ((Q(0),Q(0)), (Q(1,4),Q(3,4)), (Q(0),Q(3))):
                result = nonnegative_part(Q(a),Q(b),Q(c),left,right)
                vertex = max(left,min(right,Q(b,2*c)))
                peak = a+b*vertex-c*vertex**2
                if peak < 0:
                    self.assertIsNone(result)
                    continue
                self.assertIsNotNone(result)
                lo,hi,bound = result
                self.assertEqual(bound,peak)
                self.assertLessEqual(lo,vertex)
                self.assertGreaterEqual(hi,vertex)
                for j in range(17):
                    x = left+j*(right-left)/16
                    if a+b*x-c*x*x >= 0:
                        self.assertLessEqual(lo,x)
                        self.assertGreaterEqual(hi,x)

    def test_binomial_reference_at_the_endpoints_and_midpoint(self):
        ce=(3+sqrt(10))/(6*sqrt(2*pi))
        for n in range(14,23):
            for i in (150,220,330,410):
                lo,hi=Q(i,840),Q(i+1,840)
                for k in range(int(n*lo)-1,int(n*hi)+3):
                    lower=reference_value(n,k,lo,hi,Q(0))
                    for p in (lo,(lo+hi)/2,hi):
                        v=p*(1-p)
                        mass=comb(n,k)*p**k*(1-p)**(n-k)
                        cdf=sum(comb(n,j)*p**j*(1-p)**(n-j) for j in range(k+1))
                        normal=(1+erf((k-n*p)/sqrt(2*n*v)))/2
                        actual=(ce*(1-2*v)/sqrt(n*v)+normal-float(cdf))/float(mass)
                        self.assertLessEqual(float(lower),actual+1e-13)

    def test_sixth_moment_from_the_squared_magnitude(self):
        for law in laws():
            radius_sq = max(x*x for x in law)
            fourth = expect(law,lambda x:x**4)
            sixth = expect(law,lambda x:x**6)
            if radius_sq == 1:
                self.assertEqual(sixth,1)
            else:
                upper = radius_sq*fourth-(radius_sq-fourth)**2/(radius_sq-1)
                self.assertLessEqual(sixth,upper)

    def test_one_period_moments_against_quadrature(self):
        from math import sin
        # A diagnostic independent of the analytic chord proof.
        points = 2048
        for s in (2,4,8,16,32):
            common = sqrt(pi/(8*s))
            zeroth = common + exp(-s/2)*min(1/2,1/s)
            second = common/(16*s) + exp(-s/2)*min(7/96,1/(16*s)+3/(8*s*s))
            for power,bound in ((0,zeroth),(2,second)):
                midpoints = ((i+1/2)/points-1/2 for i in range(points))
                integral = sum(x**power*exp(-s*sin(pi*x)**2) for x in midpoints)/points
                self.assertLessEqual(integral,bound)
