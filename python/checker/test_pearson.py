"""Independent finite-law checks of the Pearson and Gaussian calculations."""
from fractions import Fraction as Q
import math
import unittest

from test_geometry import expect, laws
from fourier import pearson_fifth_bound


class MatchedTwoPointLaw(unittest.TestCase):
    def test_defect_quadrature_and_fourier_triangle(self):
        for law in laws():
            if expect(law, lambda x: x**3) < 0:
                law = {-x: weight for x, weight in law.items()}
            t = expect(law, lambda x: x**3)
            moments = [expect(law, lambda x: x**k) for k in range(7)]
            nu = {x: weight*(x*x-t*x-1)**2 for x, weight in law.items()}
            defect = sum(nu.values())
            self.assertEqual(defect, moments[4]-1-t*t)
            self.assertEqual(moments[5], t**3+2*t+expect(nu, lambda x: x+2*t))
            self.assertEqual(moments[6], 1+3*t*t+t**4+expect(nu, lambda x: (x+t)**2+2*t*t+2))
            y = expect(nu, lambda x: x)/defect if defect else Q(0)
            radius = max(map(abs, law))
            self.assertLessEqual(abs(y), radius)
            z120, c144 = 10*t-moments[5], t*(3-moments[4])
            binary, c_binary = 8*t-t**3, t*(2-t*t)
            self.assertEqual((z120, c144), (binary-(2*t+y)*defect, c_binary-t*defect))
            # An independently chosen loose cap makes nontrivial barycentric weights.
            cap = moments[4]+Q(1,7)
            available = cap-1-t*t
            fraction = defect/available
            plus = (1+y/radius)*fraction/2
            minus = fraction-plus
            self.assertTrue(min(plus, minus, 1-fraction) >= 0)
            end_plus = binary-(2*t+radius)*available
            end_minus = binary-(2*t-radius)*available
            self.assertEqual(z120, (1-fraction)*binary+plus*end_plus+minus*end_minus)
            self.assertEqual(c144, (1-fraction)*c_binary+fraction*(c_binary-t*available))
            r = max(radius, 2*t)
            price = r*available+abs((10-2*cap)*t+t**3)
            self.assertLessEqual(abs(z120), price)
            for lo,hi in ((Q(0),t),(t,t),(max(Q(0),t-Q(1,5)),t+Q(1,7))):
                self.assertLessEqual(abs(z120),pearson_fifth_bound(radius,cap,lo,hi))
            self.assertLessEqual(moments[6], radius**2*cap)

    def test_gaussian_formula_against_split_quadrature(self):
        # Independent numerical diagnostic. The manuscript proves the identity.
        normalizer = math.sqrt(math.pi/2)
        def integrate(f, a, b):
            pieces = 512
            h = (b-a)/pieces
            return h/3*(f(a)+f(b)+sum((4 if j%2 else 2)*f(a+j*h)
                                         for j in range(1,pieces)))
        for z, c in ((-1,-1),(-1,2),(0,1),(3,0),(1,1),(3,1),(.1,2),(10,1),(1,.05)):
            same_sign = z*c > 0
            points = [0, math.sqrt(z/c), 14] if same_sign else [0, 14]
            def integrand(x):
                return math.exp(-x*x/2)*abs(z*x*x-c*x**4)
            numerical = sum(integrate(integrand,a,b) for a,b in zip(points,points[1:]))
            if same_sign:
                a, b = abs(z), abs(c)
                r = math.sqrt(a/b)
                value = normalizer*(a-3*b)*(2*math.erf(r/math.sqrt(2))-1)
                value += 6*math.sqrt(a*b)*math.exp(-r*r/2)
            else:
                value = normalizer*(abs(z)+3*abs(c))
            self.assertAlmostEqual(numerical, value, delta=0.000002)

