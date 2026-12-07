"""Independent checks for the Hermite majorant and the averaged binomial comparison."""
import json
import math
import re
from pathlib import Path
import unittest
from dataclasses import replace
from decimal import Decimal, localcontext
from fractions import Fraction as Q
from itertools import product

from enclosures import NoiseTriangle, enclose
from exact import Interval, sqrt_down, sqrt_up
from fourier import exp_negative
from phase import signed_window
from quartics import compare_group, first_possible_index
from staircase import dominates_steps, hermite, uniform_mass_ratio

B_MIN, B_MAX = Q(4,27), Q(6,5)
MASS_RATIO = Q(17,15)
SAMPLE_SHAPES = ((0,-2,1,0,0), (0,0,MASS_RATIO,0,0),
                 hermite(MASS_RATIO,Q(2,5)), hermite(MASS_RATIO,B_MAX))
SAMPLE_BOX = NoiseTriangle(*map(Q, ('.26','.49','1/3','.57','.1','.965','1.51','1.14','.1','.1')))


class ExactEndpoints(unittest.TestCase):
    def test_integer_count_on_closed_phase_endpoints(self):
        fifth = replace(SAMPLE_BOX, p_low=Q(1,5), p_high=Q(1,5),
                        threshold_minus=0, threshold_plus=0)
        origin = Interval(Q(0), Q(0))
        self.assertEqual(first_possible_index(fifth, 19, origin), 20)
        half = replace(fifth, p_low=Q(1,2), p_high=Q(1,2))
        for u in (Q(-1,2), Q(1,2)):
            self.assertEqual(first_possible_index(half, 19, Interval(u,u)), 19)
        rare = replace(fifth, p_low=Q(1,48), p_high=Q(1,48))
        self.assertEqual(first_possible_index(rare, 19, origin), 31)

    def test_compulsory_defect_is_paid_at_the_actual_index(self):
        floor, total, compulsory = 19, Q(17), Q(4,5)
        box = replace(SAMPLE_BOX,index_ceiling=total/compulsory)
        for n in (19, 20, 21):
            remaining = box.with_index_floor(floor,n)
            expected = (total-n*compulsory)/(total-floor*compulsory)
            for field in ("noise","lower_noise","upper_noise"):
                self.assertEqual(getattr(remaining,field),expected*getattr(box,field))
        self.assertIsNone(box.with_index_floor(floor,22))
        self.assertIsNone(replace(box,index_ceiling=Q(21)).with_index_floor(floor,21))
        self.assertEqual(SAMPLE_BOX.with_index_floor(floor,22), SAMPLE_BOX)

    def test_uniform_measured_credit_against_exact_binomial_masses(self):
        from math import comb
        from phase import Window
        from quartics import measured_credit
        cell = replace(SAMPLE_BOX, p_low=Q(24,100), p_high=Q(26,100), rho_lower=Q(7,4))
        window = Window(Q(-1),Q(1),0,0,Q(1))
        credit = measured_credit(cell, window, 20)
        self.assertGreater(credit, 0)
        for n in (20, 37, 89):
            for p in (cell.p_low, Q(1,4), cell.p_high):
                v = p*(1-p)
                for k in range((n*p-1).__ceil__(), (n*p+1).__floor__()+1):
                    mass = sqrt_up(Q(n))*comb(n,k)*p**k*(1-p)**(n-k)
                    actual_lower = Q('.40972')*(cell.rho_lower-(1-2*v)/sqrt_down(v))/mass
                    self.assertLessEqual(credit, actual_lower)

    def test_uniform_table_matches_replay(self):
        from check import ALL_MOMENTS
        root = Path(__file__).resolve().parents[1]
        log = (root/"checks"/"uniform-induction.txt").read_text(encoding="utf-8")
        n = ALL_MOMENTS.floor
        self.assertEqual(log.splitlines()[0],
                         f"PASS for every n >= {n} and rho <= {ALL_MOMENTS.moment_cap}.")
        tables = json.loads((root / "checks" / "tables.json").read_text(encoding="utf-8"))
        table = tables["uniform_comparison"]
        for key, printed in table["counts"].items():
            observed = re.search(rf"(?m)^\s*{re.escape(key)}: (\d+)",log)
            expected = int(observed.group(1)) if observed else 0
            self.assertEqual(printed, expected, key)
        self.assertEqual(table["probability_strips"], ALL_MOMENTS.probability_strips)

    def test_outward_elementary_functions(self):
        for x in (Q(0), Q(1, 10**28), Q(1, 3), Q(2), Q(3, 5), Q(240)):
            a, b = sqrt_down(x), sqrt_up(x)
            self.assertLessEqual(a*a, x)
            self.assertGreaterEqual(b*b, x)
            with localcontext() as ctx:
                ctx.prec = 70
                z = Decimal(-x.numerator)/Decimal(x.denominator)
                upper = exp_negative(x)
                self.assertGreaterEqual(Decimal(upper.numerator)/Decimal(upper.denominator), z.exp())


    def test_outward_inclusion_in_every_coordinate(self):
        box=SAMPLE_BOX
        for field,direction in (("p_low",-1),("p_high",1),("outward_left",1),
                                ("outward_right",1),("noise",1),("separation",-1),
                                ("threshold_minus",1),("threshold_plus",1),
                                ("lower_noise",1),("upper_noise",1)):
            wider=replace(box,**{field:getattr(box,field)+Q(direction,10**8)})
            self.assertEqual(enclose([box,wider]),wider)
            self.assertEqual(enclose([wider,box]),wider)

    def test_staircase_including_jump_values(self):
        for P in SAMPLE_SHAPES:
            self.assertTrue(dominates_steps(P,MASS_RATIO))
            for x in (Q(-3),Q(-2),Q(-1),Q(-1,2),Q(0),Q(1),Q(4)):
                value=sum(a*x**i for i,a in enumerate(P))
                stair=-int(x>0)+MASS_RATIO*max(0,math.floor(-x))
                self.assertGreaterEqual(value,stair)
        self.assertFalse(dominates_steps((0,0,0,0,0),MASS_RATIO))

    def test_hermite_interpolation(self):
        for b in (B_MIN, Q(2,5), B_MAX):
            P = hermite(MASS_RATIO, b)
            self.assertEqual(P[0],0)
            self.assertEqual(sum(P),-1)
            self.assertEqual(sum(i*x for i,x in enumerate(P)),0)
            self.assertEqual(sum((-1)**i*x for i,x in enumerate(P)),Q(17,15))
        self.assertEqual(sum((-2)**i*x for i,x in enumerate(hermite(MASS_RATIO,B_MIN))),2*MASS_RATIO)

    def test_uniform_mass_ratio_includes_later_indices(self):
        # A cell can straddle two possibilities for k. Test both sides of the mode.
        floor = 21
        lo, hi = Q(1,5), Q(1,4)
        for delta_low in (Q(-3,2), Q(-3,4), Q(0)):
            ratio = uniform_mass_ratio(floor, lo, hi, delta_low)
            for n in (floor, 3*floor, 101):
                for p in (lo, (lo+hi)/2, hi):
                    k = math.ceil(n*p+delta_low)
                    term = Q(1)
                    for j in range(1,n-k+1):
                        term *= (n-k-j+1)*p/((k+j)*(1-p))
                        self.assertLessEqual(term,ratio)
        self.assertEqual(uniform_mass_ratio(floor,lo,hi,Q(0)),1)

    def test_centered_fourth_moment(self):
        # Distinct laws make the missing diagonal corrections visible.
        laws=(({Q(-1,4):Q(1,11),Q(1,40):Q(10,11)}),
              ({Q(-1,40):Q(20,21),Q(1,2):Q(1,21)}),
              ({Q(-1,5):Q(1,9),Q(1,40):Q(8,9)}))
        moments=[[sum(p*x**j for x,p in law.items()) for j in range(5)] for law in laws]
        for m in moments:self.assertEqual(m[1],0)
        t=sum(m[2] for m in moments)
        m3=sum(m[3] for m in moments)
        m4=sum(m[4] for m in moments)+3*(t*t-sum(m[2]**2 for m in moments))
        y=Q(-1,8)
        for P in SAMPLE_SHAPES:
            total=Q(0)
            for draw in product(*(list(law.items()) for law in laws)):
                w=sum(x for x,p in draw)
                total+=math.prod(p for x,p in draw)*sum(a*(y+w)**j for j,a in enumerate(P))
            coefficients=[sum(P[j]*math.comb(j,i)*y**(j-i) for j in range(i,5)) for i in range(5)]
            self.assertEqual(total,coefficients[0]+coefficients[2]*t+coefficients[3]*m3+coefficients[4]*m4)

    def test_full_phase_cover(self):
        box=NoiseTriangle(*map(Q,('1/3','281/840','.36807','.578','.12783','.96475',
                                  '1.61813','1.23209','.12783','.09586')))
        used,margin=compare_group(box,31)
        self.assertGreater(sum(used.values()),1)
        self.assertGreater(margin,Q(1,10000))
        self.assertIsNone(compare_group(replace(box,lower_noise=Q(1),upper_noise=Q(1)),31))

    def test_cross_term_at_the_variance_vertices(self):
        caps=(Q(1,8),Q(2,25))
        weights=(Q(21,20),Q(9,10))
        for a,b in product(range(9),repeat=2):
            if a+b>8:continue
            shares=(Q(a,8),Q(b,8))
            t=sum(x*y*w for x,y,w in zip(shares,caps,weights))
            upper=sum(x*(y*w)**2 for x,y,w in zip(shares,caps,weights))
            self.assertLessEqual(t*t,upper)

    def test_gaussian_and_stirling_constants(self):
        # Alternating arctangent sums give rational lower/upper endpoints for pi.
        def atan_bounds(x):
            p = sum(((-1)**j*x**(2*j+1)/(2*j+1) for j in range(5)), Q(0))
            return p-x**11/11, p
        a, b = atan_bounds(Q(1, 5)), atan_bounds(Q(1, 239))
        pl, ph = (4*(4*a[0]-b[1]), 4*(4*a[1]-b[0]))
        self.assertLess(Q(333, 106), pl)
        self.assertLess(ph, Q(22, 7))
        self.assertLess(2*ph*Q('.39894')**2, 1)
        self.assertGreater(2*pl*Q('.39895')**2, 1)
        self.assertLess(6*Q('.4095'), (3+sqrt_down(Q(10)))*Q('.39894'))
        self.assertLess((3+sqrt_up(Q(10)))**2, 72*pl*Q('.40974')**2)
        for k in range(1, 120):
            self.assertGreaterEqual(Q(1, 3*(2*k+1)**2), Q(1, 12*k+1)-Q(1, 12*k+13))
        for j, power, upper in ((3, 2, Q('1.203')), (5, 4, Q('1.038'))):
            self.assertLess(sum((Q(1, k**j) for k in range(1, 21)), Q(1, power*20**power)), upper)

    def test_direct_binomial_masses_and_average_density(self):
        # An independent numerical spot test. The binomial probabilities
        # are formed by comb and exact rational powers; floats enter only
        # in the normal pdf in this test, never in the proof calculation.
        checked = 0
        for box in (SAMPLE_BOX,replace(SAMPLE_BOX,threshold_minus=Q(-1,4)),
                    replace(SAMPLE_BOX,threshold_plus=Q(-1,4))):
            cut=Q(1,8)
            for n, p, lam in product((35, 57, 118, 401),
                                    (box.p_low, (box.p_low+box.p_high)/2, box.p_high),
                                    (Q(0), box.noise/3, box.noise)):
                v = p*(1-p)
                w = v+lam/n
                np = n*p
                phases = (-Q(1, 2), -cut, Q(0), cut, Q(1, 2))
                for al, ah in zip(phases, phases[1:]):
                    window = signed_window(box, 35, al, ah)
                    u = (al+ah)/2
                    for k in range(math.floor(np)-1, math.ceil(np)+2):
                        H = float(k-np+u)/math.sqrt(float(w))
                        if not -float(box.threshold_minus) <= H <= float(box.threshold_plus):
                            continue
                        mass = math.comb(n, k)*p**k*(1-p)**(n-k)
                        self.assertGreaterEqual(math.sqrt(n)*float(mass), float(window.mass)-1e-13)
                        scale=math.sqrt(float(2*n*w))
                        change=(math.erf(float(k-np+u)/scale)-math.erf(float(k-np)/scale))/2
                        average=change/(float(u)*float(mass))
                        self.assertLessEqual(float(window.average_low)-1e-12,average)
                        self.assertLessEqual(average,float(window.average_high)+1e-12)
                        mode = max(k+1, min(n, math.floor((n+1)*p)))
                        mass_hi = math.comb(n, mode)*p**mode*(1-p)**(n-mode)
                        self.assertLessEqual(mass_hi/mass, MASS_RATIO)
                        checked += 1
        self.assertGreater(checked, 100)


if __name__ == "__main__":
    unittest.main()

