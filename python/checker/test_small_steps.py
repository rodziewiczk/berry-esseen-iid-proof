"""Independent exact tests for conditioning, interval endpoints, moment coverage and rays."""
from fractions import Fraction as Q
from itertools import product
from math import comb
from pathlib import Path
import csv
import io
import json
import unittest
import zipfile

from small_steps import (MOMENT_UNIT, UNIT, MomentBox, apply_stage, check_partition,
                         cubic_ray, intercept, normal_lower, read_rows, target, verify_box)

def two_point(v):
    """The standardized law on {-1/v,v}."""
    return ((-1/v,v*v/(1+v*v)),(v,1/(1+v*v)))

def expected(law, fn):
    return sum(w*fn(x) for x,w in law)

class MomentProof(unittest.TestCase):
    def test_gaussian_reference_and_normalization(self):
        self.assertEqual(normal_lower(4,Q(0)),Q(1,2))
        for m,h,tenmillionths in [(4,2,8413447),(4,-2,1586552),(4,4,9772498),
                                   (9,-6,227501),(2,1,7602499)]:
            p=normal_lower(m,Q(h))
            self.assertLessEqual(Q(tenmillionths,10**7),p)
            self.assertLess(p,Q(tenmillionths+1,10**7))
        self.assertEqual(target(4),Q(4097,20000))

    def test_bernstein_intercept_dominates_every_step(self):
        d=3
        slopes=(831,-213,193,1700);cost=202
        heights=[k%5*834-100 for k in range(8*d)]
        offset=Q(intercept(d,slopes,cost,heights,399,612),3*d**3)
        def poly(x):
            a,b,c,e=slopes
            return offset+a*x+b*x*x+c*x**3+(e+cost)*abs(x)**3
        for i,y in enumerate(heights,-4*d):
            for r in range(9):self.assertGreaterEqual(poly((Q(i)+Q(r,8))/d),y)
        for t in (Q(0),Q(1,9),Q(7),Q(80)):
            self.assertGreaterEqual(poly(-4-t),399)
            self.assertGreaterEqual(poly(4+t),612)

    def test_wrong_ray_rejected_and_expansion_exact(self):
        a,b,c,e=37,-21,13,300
        cost=19
        for sign,t in product((-1,1),(Q(0),Q(5,13),Q(7))):
            x=sign*(4+t)
            coeff=cubic_ray((a,b,c,e),cost,sign)
            self.assertEqual(sum(v*t**k for k,v in enumerate(coeff)),
                             a*x+b*x**2+c*x**3+(e+cost)*abs(x)**3)
        with self.assertRaisesRegex(ValueError,'unbounded ray'):
            intercept(1,(0,0,9,0),0,[0]*8,0,0)

    def test_feasible_boundary_may_not_be_removed(self):
        with self.assertRaisesRegex(ValueError,'uncovered'):
            check_partition([MomentBox(-50000,-1,10000,50000),
                             MomentBox(1,50000,10000,50000)],5)
        for v in (Q(2,3),Q(1),Q(4,3),Q(5)):
            law=two_point(v)
            g=expected(law,lambda x:x**3)
            r=expected(law,lambda x:abs(x)**3)
            self.assertEqual((g*g+2)**2,r*r*(g*g+4))

    def test_closed_upper_band_starts_at_its_stated_lower_moment(self):
        boxes = [MomentBox(-80000, 0, 11500, 80000),
                 MomentBox(0, 80000, 11850, 80000)]
        self.assertEqual(check_partition(boxes, 8, min_rho=11850), (2, 0))
        with self.assertRaisesRegex(ValueError, "uncovered"):
            check_partition(boxes, 8, min_rho=11849)
        with self.assertRaisesRegex(ValueError, "invalid moment band"):
            check_partition(boxes, 8, min_rho=80001)

    def test_certificate_cannot_leave_a_gap_before_the_trivial_tail(self):
        import tempfile
        from moment_bands import verify_band
        with tempfile.TemporaryDirectory() as temp:
            path = Path(temp) / "short-band.zip"
            with zipfile.ZipFile(path, "w") as archive:
                archive.writestr("index.json", json.dumps({
                    "targets": list(range(2,10)), "lower": 11850, "upper": 79999, "batches": []
                }))
            with self.assertRaisesRegex(ValueError, "different moment band"):
                verify_band(9, path)

    def test_each_target_must_cover_both_signs_of_skewness(self):
        import tempfile
        from small_steps import MomentBand, verify_cover
        # Across both tables the boxes cover the entire square, but the
        # positive-skew table omits the second readout. Coverage must fail
        # before either table of polynomial coefficients is consumed.
        batches = []
        for name, gamma, targets in (("left", [-50000, 0], [2,3,4]),
                                      ("right", [0, 50000], [3,4])):
            row = {"file": name, "divisions_per_unit": 1, "box": gamma+[10000,50000]}
            batches.append({"stages": 4, "targets": targets, "rho_cap": 5,
                            "window": [-4,2], "cost": 0, "rectangles": [row]})
        with tempfile.TemporaryDirectory() as temp:
            path = Path(temp)/"incomplete.zip"
            with zipfile.ZipFile(path, "w") as archive:
                archive.writestr("index.json", json.dumps({"targets": [2,3,4], "lower": 10000, "upper": 50000, "batches": batches}))
                for name in ("left", "right"):
                    archive.writestr(name, "coefficient data must not be read")
            with self.assertRaisesRegex(ValueError, "uncovered parameter rectangle"):
                verify_cover(path, MomentBand(10000,50000,(2,3,4),True))

    def test_common_endpoint_and_readouts(self):
        from small_steps import LOW_MOMENTS, HIGH_MOMENTS
        self.assertEqual(Q(LOW_MOMENTS.upper,MOMENT_UNIT), Q(237,200))
        self.assertEqual(LOW_MOMENTS.upper, HIGH_MOMENTS.lower)
        self.assertEqual(LOW_MOMENTS.targets, tuple(range(2,8)))
        self.assertEqual(HIGH_MOMENTS.targets, tuple(range(2,10)))
        for name,band in (("conditioning-lower.zip",LOW_MOMENTS),
                          ("conditioning-upper.zip",HIGH_MOMENTS)):
            with zipfile.ZipFile(Path(__file__).with_name(name)) as archive:
                data = json.loads(archive.read("index.json"))
            self.assertEqual((data["lower"],data["upper"]), (band.lower,band.upper))
            for m in band.targets:
                boxes = [MomentBox(*r["box"]) for batch in data["batches"] if m in batch["targets"]
                         for r in batch["rectangles"]]
                check_partition(boxes, Q(band.upper,MOMENT_UNIT), band.lower)

    def test_repeated_closed_cdf_including_atoms_on_and_beyond_rays(self):
        # This test checks actual convolutions at every internal knot, even when the
        # rows consist of arbitrary cubics. It also checks the charged sign and CDF faces.
        d=4;cost=40970;window=(-5,4);stages=3
        for law in (two_point(Q(1)),two_point(Q(4)),two_point(Q(5)),
                    ((Q(-5),Q(1,50)),(Q(0),Q(24,25)),(Q(5),Q(1,50)))):
            self.assertEqual(expected(law,lambda x:x),0)
            self.assertEqual(expected(law,lambda x:x*x),1)
            g=expected(law,lambda x:x**3);rho=expected(law,lambda x:abs(x)**3)
            def lo(x):return x.numerator*MOMENT_UNIT//x.denominator
            box=MomentBox(lo(g),lo(g)+1,lo(rho),lo(rho)+1)
            atoms={Q(0):Q(1)}
            oldlow,old=0,[]
            for m in range(1,stages+1):
                density={}
                for y,w in atoms.items():
                    for x,p in law:density[y+x]=density.get(y+x,0)+w*p
                atoms=density
                low=(window[0]-(stages-m)*4)*d;high=(window[1]+(stages-m)*4)*d
                rows={h:(1200,-620,65,1230) for h in range(low,high+1) if h%5}
                upper=apply_stage(m,low,high,d,box,cost,rows,oldlow,old)
                for i,u in enumerate(upper,low):
                    cdf=sum(p for x,p in atoms.items() if x<=Q(i,d))
                    self.assertLessEqual(cdf-Q(m*cost,UNIT)*rho,Q(u,UNIT))
                oldlow,old=low,upper

    def test_reject_duplicate_and_unwitnessed_target(self):
        raw=b'stage,threshold,a1,a2,a3,a4\n1,0,0,0,0,0\n1,0,0,0,0,0\n'
        with self.assertRaisesRegex(ValueError,'duplicate'):read_rows(raw,4,(-4,2),1)
        with self.assertRaisesRegex(ValueError,'target not proved'):
            verify_box(MomentBox(-100,100,10000,10500),8,[{}]*4,(-4,2),[4],40970)

if __name__=='__main__':unittest.main()
