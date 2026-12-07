"""Independent checks for the fixed-index comparison and the first Fourier arc."""
import cmath
import json
import math
import re
import unittest
import zipfile
from fractions import Fraction as Q
from pathlib import Path

from fixed_jump import mass, reference_value
from staircase import incoming_ratio, profiles
from test_geometry import expect, laws


class FixedJumpTests(unittest.TestCase):
    def test_measured_moment_pays_for_one_whole_variance_triangle(self):
        from dataclasses import replace
        from export_phase15 import measured_example, phase_bytes
        from fixed_jump import compare_at_counts
        observed = measured_example()
        published = []
        self.assertIsNone(compare_at_counts(replace(observed, rho_lower=Q(1)), 15, adjacent_counts=True,
                                            on_triangle=lambda *row: published.append(row)))
        self.assertEqual(published, [])
        used, margin = compare_at_counts(observed, 15, adjacent_counts=True)
        self.assertGreater(used['measured moment: outgoing square'], 0)
        self.assertGreater(margin, Q(1,10000))
        rows = phase_bytes().splitlines()
        self.assertEqual([len(row.split()) for row in rows], [2, 4, 5, 7, 7])
        self.assertEqual(rows[2], b"0 -8/7 16/49 0 0")

    def test_adjacent_count_closes_an_eighteen_summand_cell(self):
        from enclosures import NoiseTriangle
        from fixed_jump import compare_at_counts
        cell = NoiseTriangle(p_low=Q(4,21), p_high=Q(27,140),
                             outward_left=Q('.58192'), outward_right=Q('.83333'),
                             noise=Q('.30134'), separation=Q(701,800),
                             threshold_minus=Q('.44687'), threshold_plus=Q('-.34736'),
                             lower_noise=Q('.30134'), upper_noise=Q('.11427'))
        self.assertIsNone(compare_at_counts(cell, 18))
        used, margin = compare_at_counts(cell, 18, adjacent_counts=True)
        self.assertTrue(used)
        self.assertGreater(margin, Q(1,10000))

    def test_adjacent_references_give_the_same_event_at_an_atom(self):
        from itertools import product
        n,p = 4,Q(2,5)
        c = Q(1,2)
        lower = {Q(-1,4):Q(1,2),Q(1,4):Q(1,2)}
        upper = {Q(-1,4):Q(2,3),Q(1,2):Q(1,3)}
        def weighted_sums(k):
            possibilities = [upper]*k+[lower]*(n-k)
            for choices in product(*(a.items() for a in possibilities)):
                yield sum(x for x,_ in choices), math.prod(w for _,w in choices)
        for threshold in (Q(7,4),Q(2),Q(9,4)):
            actual = sum(mass(n,j,p)*w for j in range(n+1)
                         for x,w in weighted_sums(j) if j+x<=threshold)
            for k in (1,2,3):
                u = threshold-k
                ratio = incoming_ratio(n,k,p)
                base = sum(mass(n,j,p) for j in range(k+1))
                majorant = sum(w*(-int(x>u)+ratio*max(0,(u-x)//c))
                               for x,w in weighted_sums(k))
                self.assertLessEqual(actual-base,mass(n,k,p)*majorant)

    def test_receipt_domains_match_the_finite_schedule(self):
        from check import ALL_MOMENTS, FIXED
        directory = Path(__file__).resolve().parents[1]/"checks"
        receipts = {int(p.stem.split("-")[-1]):p for p in directory.glob("binomial-*.txt")}
        self.assertEqual(set(receipts),set(FIXED))
        for n,cover in FIXED.items():
            lines = receipts[n].read_text(encoding="utf-8").splitlines()
            self.assertEqual(lines[0],f"PASS for n = {n} and rho <= {cover.moment_cap}.")
            self.assertEqual(lines[1],f"Probability strips: {cover.probability_strips}")
        first_full = min(n for n, cover in FIXED.items() if cover.moment_cap == ALL_MOMENTS.moment_cap)
        tables = json.loads((directory / "tables.json").read_text(encoding="utf-8"))
        self.assertEqual(first_full, tables["full_fixed_comparison_from"])
        for n in range(first_full, ALL_MOMENTS.floor):
            self.assertEqual(FIXED[n].moment_cap, ALL_MOMENTS.moment_cap)

    def test_paper_intervals_meet_the_other_checks(self):
        from check import ALL_MOMENTS, FIXED
        from moment_bands import ARCHIVE, INDICES
        from small_steps import MOMENT_UNIT, target

        checker = Path(__file__).resolve().parent
        tables = json.loads((checker.parent / "checks" / "tables.json").read_text(encoding="utf-8"))
        printed = {int(n): Q(cap) for n, cap in tables["jump_intervals_from_one"].items()}
        first_full = min(n for n, cover in FIXED.items() if cover.moment_cap == ALL_MOMENTS.moment_cap)
        self.assertEqual(set(printed),set(range(8,14)))
        for n,lower_interval in printed.items():
            self.assertLessEqual(lower_interval,FIXED[n].moment_cap)
        self.assertEqual(FIXED[10].moment_cap, Q(tables["ten_with_bounded_support"]))
        with zipfile.ZipFile(ARCHIVE) as archive:
            band = json.loads(archive.read("index.json"))
        self.assertEqual(band["targets"], list(INDICES))
        for n in (8,9):
            self.assertEqual(printed[n], Q(band["lower"], MOMENT_UNIT))
        for n in INDICES:
            self.assertGreaterEqual(Q(band["upper"], MOMENT_UNIT) * target(n), 1)

        # The overview records the first interval at ten. The fixed comparison
        # continues from there to the compact-support conditioning interval.
        self.assertEqual(printed[10], Q(23,20))
        for n in range(10,first_full):
            self.assertEqual(FIXED[n].moment_cap, Q(71,50))
        self.assertEqual(first_full, 13)
        cap = ALL_MOMENTS.moment_cap
        self.assertEqual(cap, Q(7361, 4000))
        self.assertLessEqual(cap, Q(15, 8))
        self.assertEqual(Q("0.3031") * (1 + Q("0.646") / cap), Q("0.4095"))
        for n in range(first_full, ALL_MOMENTS.floor):
            self.assertEqual(FIXED[n].moment_cap, cap)

    def test_archived_lean_strips_use_the_same_two_moment_bounds(self):
        source = (Path(__file__).resolve().parents[2] / "lean" / "BerryEsseen"
                  / "Certificates" / "Data" / "PrawitzN10To14.lean")
        data = source.read_text(encoding="utf-8")
        def values(name):
            return [Q(int(p),int(q)) for p,q in re.findall(name+r" := ⟨(\d+), (\d+)⟩",data)]
        lower,upper = values("rhoLo"),values("rhoHi")
        self.assertEqual(len(lower),34)
        self.assertEqual((lower[0],upper[-1]),(Q(71,50),Q(15,8)))
        self.assertEqual(lower[1:],upper[:-1])
        self.assertEqual(values("hHi"),[Q(1)] * len(lower))
        for r,z,c,tau in zip(upper,values("zetaLo"),values("c"),values("tau"),strict=True):
            # z <= b(r) means z*(z+r) <= 2. Thus either imaginary bound
            # in the stored min is at least as large as the printed one.
            self.assertGreaterEqual(z,0)
            self.assertLessEqual(z*(z+r),2)
            self.assertGreaterEqual(z*z,(5-2*r)/3)
            self.assertGreaterEqual(c,Q(56,25))
            self.assertLessEqual(c,Q(13,5))
            self.assertEqual(tau,Q(3,10))

    def test_incoming_mass_at_every_count(self):
        for n in (8, 15, 21):
            for h in (Q(2, 9), Q(3, 7), Q(4, 5)):
                for k in range(1, n):
                    bound = incoming_ratio(n, k, h)
                    for p in (h-Q(1, 100), h):
                        for j in range(k+1, n+1):
                            self.assertLessEqual(mass(n, j, p), bound*mass(n, k, p))

    def test_profiles_at_and_around_the_discontinuities(self):
        for ratio in (Q(5, 8), Q(1), Q(17, 15), Q(3, 2)):
            shapes = profiles(ratio)
            self.assertTrue(shapes)
            for _, polynomial in shapes:
                for j in range(-5, 4):
                    for offset in (Q(-1, 1000), Q(0), Q(1, 1000)):
                        x = j + offset
                        step = -int(x>0) + ratio*max(0, math.floor(-x))
                        self.assertGreaterEqual(sum(b*x**i for i,b in enumerate(polynomial)), step)

    def test_signed_phase_ordinate(self):
        normal = lambda z: (1+math.erf(z/math.sqrt(2)))/2
        ce = (3+math.sqrt(10))/(6*math.sqrt(2*math.pi))
        for n in (8, 11, 19, 21):
            for lo in (Q(1, 5), Q(2, 5), Q(3, 5)):
                hi = lo + Q(1, 400)
                k = round(n*lo)
                for u in (Q(-1, 2), Q(-1, 8), Q(0), Q(1, 8), Q(1, 2)):
                    bound = reference_value(n, k, lo, hi, u)
                    for p in (lo, (lo+hi)/2, hi):
                        v = p*(1-p)
                        ordinal = normal((k+u-n*p)/math.sqrt(n*v))
                        cdf = sum(mass(n,j,p) for j in range(k+1))
                        truth = (ce*(1-2*v)/math.sqrt(n*v)+ordinal-float(cdf))/float(mass(n,k,p))
                        self.assertLessEqual(float(bound), truth+1e-12)

    def test_first_arc_including_binary_equality(self):
        for law in laws():
            K = float(expect(law, lambda x: x**4)+3)
            for j in range(1, 16):
                u = 2*math.pi*j/(16*math.sqrt(K))
                phi = sum(float(m)*cmath.exp(1j*u*float(x)) for x,m in law.items())
                bound = 1-4*math.sin(u*math.sqrt(K)/2)**2/K
                self.assertLessEqual(abs(phi)**2, bound+2e-14)
                if len(law) == 2:
                    self.assertAlmostEqual(abs(phi)**2, bound, places=13)
