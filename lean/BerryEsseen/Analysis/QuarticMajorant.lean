module

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# A matched-slope quartic majorant

This file formalizes the pointwise statement of `dc:explicit-majorant` and the
polynomial `dc:q0` in the manuscript at commit
`a3fa085bd70d599bc72bef442f8dbd35b7442ec9`.

The construction is algebraic. The final bound is for every real argument,
including zero and all knots of the incoming floor. No probabilistic reduction,
acquisition theorem or finite certificate campaign is assumed or claimed here.
-/

@[expose] public section

namespace BerryEsseen

noncomputable section

/-- The quartic from manuscript equation `dc:q0`. -/
def tailQuartic (z : ℝ) : ℝ := -z - z ^ 2 / 2 + z ^ 4 / 2

/-- The exact identity also recorded as certificate C1. -/
theorem tailQuartic_add_one (z : ℝ) :
    tailQuartic z + 1 = (z - 1) ^ 2 * (z ^ 2 / 2 + z + 1) := by
  unfold tailQuartic
  ring

/-- The outgoing side of the majorant is bounded below by -1 everywhere. -/
theorem tailQuartic_ge_neg_one (z : ℝ) : -1 ≤ tailQuartic z := by
  have hfactor : 0 ≤ z ^ 2 / 2 + z + 1 := by
    nlinarith only [sq_nonneg (z + 1)]
  have hprod := mul_nonneg (sq_nonneg (z - 1)) hfactor
  rw [← tailQuartic_add_one] at hprod
  linarith only [hprod]

/-- On the negative ray no quadratic repair is needed for nonnegativity. -/
theorem tailQuartic_neg_nonneg {y : ℝ} (hy : 0 ≤ y) : 0 ≤ tailQuartic (-y) := by
  by_cases hy1 : y ≤ 1
  · have hsmall := mul_nonneg hy (sub_nonneg.mpr hy1)
    unfold tailQuartic
    nlinarith only [hy, hsmall, sq_nonneg (y ^ 2)]
  · have hlarge : 1 ≤ y := le_of_not_ge hy1
    have hsq : 1 ≤ y ^ 2 := by nlinarith only [hlarge, sq_nonneg (y - 1)]
    have hfourth := mul_nonneg (sq_nonneg y) (sub_nonneg.mpr hsq)
    unfold tailQuartic
    nlinarith only [hy, hfourth]

/-- The two nonnegative parts of the quadratic repair, in ray coordinates. -/
def rayRepair (t r : ℝ) : ℝ :=
  max 0 ((1 - t ^ 2) / 2) + max 0 (r - 1) / t

theorem rayRepair_nonneg {t : ℝ} (ht : 0 < t) (r : ℝ) :
    0 ≤ rayRepair t r := by
  exact add_nonneg (le_max_left _ _)
    (div_nonneg (le_max_left _ _) ht.le)

/-- Beyond t, the quadratic repair pays the complete linear incoming envelope.
The price r may have either sign; the manuscript application has r ≥ 0. -/
theorem tailQuartic_repaired_ray {t y : ℝ} (ht : 0 < t) (hty : t ≤ y) (r : ℝ) :
    r * y ≤ tailQuartic (-y) + rayRepair t r * y ^ 2 := by
  have hy : 0 ≤ y := ht.le.trans hty
  have hsquare : t ^ 2 ≤ y ^ 2 := by
    have h := mul_nonneg (sub_nonneg.mpr hty) (add_nonneg hy ht.le)
    nlinarith only [h]
  have hfirst : 0 ≤ max 0 ((1 - t ^ 2) / 2) + (y ^ 2 - 1) / 2 := by
    have h := le_max_right (0 : ℝ) ((1 - t ^ 2) / 2)
    linarith only [h, hsquare]
  have hfirst_paid := mul_nonneg (sq_nonneg y) hfirst
  have hsecond : 0 ≤ max 0 (r - 1) / t :=
    div_nonneg (le_max_left _ _) ht.le
  have hsecond_paid : max 0 (r - 1) * y ≤ (max 0 (r - 1) / t) * y ^ 2 := by
    calc
      max 0 (r - 1) * y = (max 0 (r - 1) / t) * (t * y) := by
        rw [← mul_assoc, div_mul_cancel₀ _ ht.ne']
      _ ≤ (max 0 (r - 1) / t) * (y * y) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hty hy) hsecond
      _ = (max 0 (r - 1) / t) * y ^ 2 := by ring
  have hlinear : (r - 1) * y ≤ max 0 (r - 1) * y :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) hy
  unfold tailQuartic rayRepair
  nlinarith only [hfirst_paid, hsecond_paid, hlinear]

/-- The exact eta in manuscript Lemma `dc:explicit-majorant`. -/
def matchedSlopeEta (a c R₀ : ℝ) : ℝ := rayRepair (a * c) (R₀ / (a * c))

/-- The repaired polynomial P(z). -/
def matchedSlopeMajorant (a c R₀ z : ℝ) : ℝ :=
  tailQuartic (a * z) + matchedSlopeEta a c R₀ * (a * z) ^ 2

/-- The original incoming floor reward; the maximum is taken after casting
an integer floor to the reals, so it has the manuscript's exact value. -/
def incomingFloorReward (c R₀ z : ℝ) : ℝ :=
  R₀ * max 0 (Int.floor (-z / c) : ℝ)

theorem matchedSlopeMajorant_zero (a c R₀ : ℝ) :
    matchedSlopeMajorant a c R₀ 0 = 0 := by
  simp [matchedSlopeMajorant, tailQuartic]

/-- Full pointwise global majorant. The event is strictly z > 0; z = 0 and
all integer knots on the incoming side are included in this theorem. -/
theorem matchedSlopeMajorant_bound {a c R₀ : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hR₀ : 0 ≤ R₀) (z : ℝ) :
    -(if 0 < z then (1 : ℝ) else 0) + incomingFloorReward c R₀ z ≤
      matchedSlopeMajorant a c R₀ z := by
  have ht : 0 < a * c := mul_pos ha hc
  have heta : 0 ≤ matchedSlopeEta a c R₀ := rayRepair_nonneg ht _
  have hrepair := mul_nonneg heta (sq_nonneg (a * z))
  by_cases hz : 0 < z
  · have hq : -z / c ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith only [hz]) hc.le
    have hfloor : (Int.floor (-z / c) : ℝ) ≤ 0 := (Int.floor_le _).trans hq
    simp only [incomingFloorReward, max_eq_left hfloor, mul_zero, ite_eq_left hz, add_zero]
    unfold matchedSlopeMajorant
    linarith only [tailQuartic_ge_neg_one (a * z), hrepair]
  · have hz0 : z ≤ 0 := le_of_not_gt hz
    by_cases hzc : -c < z
    · have hq : -z / c < 1 := (div_lt_one hc).mpr (by linarith only [hzc])
      have hfloor_int_le : Int.floor (-z / c) ≤ 0 :=
        Int.floor_le_iff.mpr (by simpa only [Int.cast_zero, zero_add] using hq)
      have hfloor : (Int.floor (-z / c) : ℝ) ≤ 0 := by exact_mod_cast hfloor_int_le
      have hy : 0 ≤ -(a * z) := neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos ha.le hz0)
      have hquartic := tailQuartic_neg_nonneg hy
      simp only [neg_neg] at hquartic
      simp only [incomingFloorReward, max_eq_left hfloor, mul_zero, ite_eq_right hz,
        neg_zero, add_zero]
      exact add_nonneg hquartic hrepair
    · have hzc0 : z ≤ -c := le_of_not_gt hzc
      have hy : a * c ≤ -(a * z) := by
        have h := mul_le_mul_of_nonneg_left hzc0 ha.le
        linarith only [h]
      have hq : 0 ≤ -z / c := div_nonneg (neg_nonneg.mpr hz0) hc.le
      have hfloor : max 0 (Int.floor (-z / c) : ℝ) ≤ -z / c :=
        max_le hq (Int.floor_le _)
      have hreward := mul_le_mul_of_nonneg_left hfloor hR₀
      have hray := tailQuartic_repaired_ray ht hy (R₀ / (a * c))
      have hid : R₀ / (a * c) * -(a * z) = R₀ * (-z / c) := by
        field_simp [ha.ne', hc.ne']
      rw [hid] at hray
      simp only [neg_neg, neg_sq] at hray
      simp only [ite_eq_right hz, neg_zero, zero_add]
      exact hreward.trans hray

/-- The two conclusions of the manuscript lemma, kept together for reuse. -/
theorem matchedSlopeMajorant_spec {a c R₀ : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hR₀ : 0 ≤ R₀) :
    (∀ z : ℝ, -(if 0 < z then (1 : ℝ) else 0) + incomingFloorReward c R₀ z ≤
      matchedSlopeMajorant a c R₀ z) ∧ matchedSlopeMajorant a c R₀ 0 = 0 :=
  ⟨matchedSlopeMajorant_bound ha hc hR₀, matchedSlopeMajorant_zero a c R₀⟩

end

end BerryEsseen
