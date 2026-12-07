"""Exact tests of the signwise cubic moment bounds."""
import unittest
from fractions import Fraction as Q
from test_geometry import expect,laws

class CubicMomentLoss(unittest.TestCase):
    def test_uniform_negative_gap_charge(self):
        x = Q(37,8)
        self.assertEqual(Q(7,3)*(x**3-1)-(x**4-1)/2, Q(5597,24576))
        self.assertEqual((6-x)*(x-1)/2, Q(319,128))
        for r,R in ((Q(1), Q(6)),(Q(9,8),Q(21,8)),(Q(6,5),Q(22,5))):
            low,high = (r+R)/2,R
            for _ in range(45):
                y = (low+high)/2
                sign = (R+r)*(y**3-r**3)/3-(y**4-r**4)/2
                if sign > 0:
                    low = y
                else:
                    high = y
            upper = (R-low)*(low-r)/2
            self.assertLessEqual(upper, Q(319,128))
            for i in range(61):
                d = (R-r)*i/60
                integral = r*(R-r)*d**2/2+(R-2*r)*d**3/3-d**4/4
                self.assertLessEqual(integral, upper*(r+d)**2)

    def test_one_signwise_minorant_implies_every_earlier_loss(self):
        nonzero = 0
        for law in laws():
            m = expect(law, lambda x: max(0, x))
            rho = expect(law, lambda x: abs(x)**3)
            actual = expect(law, lambda x: abs(x)**3*(abs(x)-rho)**2)
            controls = []
            split = []
            for sign in (-1, 1):
                a = expect(law, lambda x: max(0, sign*x)**2)
                b = expect(law, lambda x: max(0, sign*x)**3)
                e = b-rho*a
                baseline = e**2/m
                positive = b*(max(0,e)/a)**2
                controls.append((baseline,positive,e**2/a))
                split.append(baseline+(b/a**2-1/m)*max(e,0)**2)
            joint = sum(split)
            self.assertLessEqual(joint, actual)
            self.assertGreaterEqual(joint, sum(c[0] for c in controls))
            self.assertGreaterEqual(joint, sum(c[1] for c in controls))
            self.assertGreaterEqual(sum(c[1] for c in controls),
                                    sum(c[2] for c in controls)**2/rho)
            nonzero += joint > 0
        self.assertGreater(nonzero, 40)
