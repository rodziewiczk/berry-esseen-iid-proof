import json
from pathlib import Path
import unittest
import zipfile
from fractions import Fraction as Q

from compact_conditioning import LOWER, UPPER, check_row, verify_support
from small_steps import MOMENT_UNIT, UNIT, MomentBox


class CompactConditioningTests(unittest.TestCase):
    def setUp(self):
        self.moments = MomentBox(0, 0, 10_000, 10_000)
        self.zero = (0, 0, 0, 0)

    def test_atom_at_left_endpoint_requires_its_own_comparison(self):
        # All cells (-4,-3], ..., (3,4] have height zero at this threshold.
        with self.assertRaisesRegex(ValueError, "atom"):
            check_row(1, -4, self.zero, 0, self.moments, 0, 1, None)
        check_row(1, -4, self.zero, UNIT, self.moments, 0, 1, None)

    def test_pure_signed_moment_cubic_at_a_closed_threshold(self):
        # 1{x <= -2} <= x_-^3/8.  Its expectation is (rho-gamma)/16.
        coeffs = (0, 0, -UNIT // 16, UNIT // 16)
        check_row(1, -2, coeffs, UNIT // 16, self.moments, 0, 1, None)
        with self.assertRaises(ValueError):
            check_row(1, -2, coeffs, UNIT // 16 - 1, self.moments, 0, 1, None)

    def test_missing_predecessor_cannot_be_ignored(self):
        with self.assertRaisesRegex(ValueError, "predecessor"):
            check_row(2, 0, self.zero, UNIT, self.moments, 0, 1, (0, [0]))

    def test_reject_noninteger_moment_endpoints(self):
        for i in range(4):
            for bad in (1.0, True, "1", None):
                box = [-1, 1, 14200, 15000]
                box[i] = bad
                with self.subTest(endpoint=i, value=bad):
                    with self.assertRaisesRegex(ValueError, "endpoints must be integers"):
                        MomentBox(*box)

    def test_large_cancellation_preserves_one_unit_of_height(self):
        # For x <= 0 the two cubes cancel, so the intercept must reach UNIT.
        box = MomentBox(-1, 1, 14200, 15000)
        a = 2**54
        slopes = (0, 0, a, a)
        height = UNIT + (a * 15001 + MOMENT_UNIT - 1) // MOMENT_UNIT
        check_row(1, 0, slopes, height, box, 0, 1, None)
        with self.assertRaises(ValueError):
            check_row(1, 0, slopes, height - 1, box, 0, 1, None)

    def test_uniform_contact_values_bound_both_outward_rays(self):
        verify_support()
        r = Q(18403, 10000)
        a, b = 26, Q(15, 2)
        gaussian = Q(2, 5) * a / 3 * (1 + (4 + 6 * (b / a) ** 2) / 50)
        self.assertLess(gaussian, Q(378, 100))
        self.assertLess(Q(378, 100) + Q(4095, 10000) * (-64 + 24 * r + 8 + r / 20), -1)
        derivative = Q(2, 5) * (Q(1, 2) + Q(5, 288)) + Q(4095, 10000) * (
            -3 + 3 * r / 4 + Q(1, 8)
        )
        self.assertLess(derivative, -Q(2, 5))

    def test_compact_rectangles_reuse_the_upper_band_partition(self):
        directory = Path(__file__).resolve().parent
        with zipfile.ZipFile(directory / "conditioning-upper.zip") as archive:
            batches = json.loads(archive.read("index.json"))["batches"]
        parents = []
        for batch in batches:
            for entry in batch["rectangles"]:
                a, b, low, high = entry["box"]
                low, high = max(low, LOWER), min(high, UPPER)
                g = max(0, a, -b)
                if low <= high and (g * g + 2 * MOMENT_UNIT**2) ** 2 <= high**2 * (
                    g * g + 4 * MOMENT_UNIT**2
                ):
                    parents.append(MomentBox(a, b, low, high))
        with zipfile.ZipFile(directory / "conditioning-compact.zip") as archive:
            boxes = [
                json.loads(archive.read(name))["box"] for name in archive.namelist()
            ]
        self.assertEqual(len(parents), 29)
        self.assertEqual(len(boxes), len(parents))
        for parent in parents:
            self.assertEqual(sum(parent.contains(*box) for box in boxes), 1)
        for box in boxes:
            self.assertEqual(sum(parent.contains(*box) for parent in parents), 1)


if __name__ == "__main__":
    unittest.main()
