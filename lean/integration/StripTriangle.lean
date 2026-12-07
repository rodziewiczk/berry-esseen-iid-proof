module

public import integration.StripNoise
public import Sharp.PhysicalCountDomain

/-! The two noise amounts in the count coordinate spend the same
remaining defect. The terminal region is consequently a triangle:
maximizing the two variances separately would enlarge it to a rectangle. -/

@[expose] public section
noncomputable section
open BerryEsseen MeasureTheory Set Sharp.IidCounts
namespace Sharp.ClusterSide

def StripData.weightCap (s : StripData) (a : Geometry) := s.p.bernoulliVariance.hi/(1-(s.next a).theta)
def StripData.gapFloor (s : StripData) (a : Geometry) :=
  RationalRoot.lower ((1-(s.next a).theta)/s.p.bernoulliVariance.hi)
def StripData.available (s : StripData) (a : Geometry) (n : ℕ) :=
  s.weightCap a * (n*(s.defect-(s.prices a).base))

theorem FinalGeometry.scale {P : ProbabilityMeasure ℝ} (law : StandardizedLaw P) {g : BoundedSupportGap P}
    {s : StripData} {a : Geometry} (h : FinalGeometry g s a) (cap : (s.next a).theta < 1) :
    0 < s.weightCap a ∧ 1/(gap P)^2 ≤ (s.weightCap a:ℝ) ∧ (s.gapFloor a:ℝ) ≤ gap P := by
  let d := gap P
  let t := (s.next a).theta
  let v := s.p.bernoulliVariance.hi
  have m : s.p.Contains (p P) := by simpa only [p,probMeasure_coe_eq_measureReal] using h.original.mass
  have prob : p P ∈ Ioo (0:ℝ) 1 := by simpa only [p,probMeasure_coe_eq_measureReal] using law.real_positive_weight_mem_Ioo
  have var := (RationalRange.bernoulli_sound m).2
  have v0 : (0:ℝ) < v := (mul_pos prob.1 (sub_pos.mpr prob.2)).trans_le var
  have vr : 0 < v := by exact_mod_cast v0
  have t0 : 0 < 1-t := sub_pos.mpr cap
  have tR : 0 < 1-(t:ℝ) := sub_pos.mpr (by exact_mod_cast cap)
  have d0 := gap_pos law
  have id : 1-totalCondVariance P = d^2*(p P*(1-p P)) := by
    change 1-totalCondVariance P = (Mixture.signGap P)^2*((P (Ioi 0):ℝ)*(1-(P (Ioi 0):ℝ)))
    rw [law.one_sub_totalCondVariance_eq]; ring
  have bound : 1-(t:ℝ) ≤ d^2*(v:ℝ) :=
    (sub_le_sub_left h.rounded.next.variance 1).trans (id.le.trans (mul_le_mul_of_nonneg_left var (sq_nonneg d)))
  refine ⟨div_pos vr t0,?_,?_⟩
  · change 1/d^2 ≤ ((v/(1-t):ℚ):ℝ)
    push_cast; apply (div_le_div_iff₀ (sq_pos_of_pos d0) tR).mpr
    linarith only [bound]
  · let ratio := (1-t)/v
    have nonneg : 0 ≤ ratio := div_nonneg t0.le vr.le
    have enclosed : (ratio:ℝ) ≤ d^2 := by
      dsimp only [ratio]; push_cast; exact (div_le_iff₀ v0).mpr bound
    have brackets := RationalRoot.brackets nonneg
    have lh : (RationalRoot.lower ratio:ℝ)^2 ≤ (ratio:ℝ) := by exact_mod_cast brackets.2.1
    exact (sq_le_sq₀ (by exact_mod_cast brackets.1) d0.le).mp (lh.trans enclosed)

/-- Increasing either intercept of the certified triangle preserves the
constraint. This accounts for the outward rounding in the terminal box. -/
theorem FinalGeometry.triangle {n : ℕ} (hn : 0 < n) {P : ProbabilityMeasure ℝ} (law : StandardizedLaw P) {g : BoundedSupportGap P}
    {s : StripData} {a : Geometry} (h : FinalGeometry g s a) (cap : (s.next a).theta < 1)
    (remaining : 0 < s.defect-(s.prices a).base) {lo hi : ℚ}
    (lower : s.available a n/(s.prices a).negative ≤ lo) (upper : s.available a n/(s.prices a).positive ≤ hi) :
    0 < lo ∧ 0 < hi ∧ 0 ≤ lowerAmountAt n P ∧ 0 ≤ upperAmountAt n P ∧
      lowerAmountAt n P/(lo:ℝ)+upperAmountAt n P/(hi:ℝ) ≤ 1 ∧ lowerAmountAt n P+upperAmountAt n P ≤ ((max lo hi:ℚ):ℝ) := by
  let c := s.prices a
  let rem := s.defect-c.base
  let W := s.weightCap a
  let cost := s.available a n
  obtain ⟨w0,actual,_⟩ := h.scale law cap
  have guard := h.guard
  simp only [StripData.roundGuard,Bool.and_eq_true,decide_eq_true_eq] at guard
  have cheap := guard.2.2.2.2.2.2.2
  have n0 : 0 < c.negative := cheap.trans_le (min_le_left _ _)
  have p0 : 0 < c.positive := cheap.trans_le (min_le_right _ _)
  have cost0 : 0 < cost := mul_pos w0 (mul_pos (Nat.cast_pos.mpr hn) remaining)
  have lo0 := (div_pos cost0 n0).trans_le lower
  have hi0 := (div_pos cost0 p0).trans_le upper
  have raw := h.rounded.paid.variances
  have scaled := sign_second law
  let d := gap P
  have ln : lowerAmountAt n P = n*negCondVariance P/d^2 := by
    unfold lowerAmountAt; rw [mul_assoc,scaled.1]; ring
  have lp : upperAmountAt n P = n*posCondVariance P/d^2 := by
    unfold upperAmountAt; rw [mul_assoc,scaled.2]; ring
  have ln0 : 0 ≤ lowerAmountAt n P := by rw [ln]; positivity [negCondVariance_nonneg P]
  have lp0 : 0 ≤ upperAmountAt n P := by rw [lp]; positivity [posCondVariance_nonneg P]
  have paid : (c.negative:ℝ)*negCondVariance P+(c.positive:ℝ)*posCondVariance P ≤ (rem:ℝ) := by
    change _ ≤ ((s.defect-c.base:ℚ):ℝ); rw [Rat.cast_sub]; linarith only [raw,h.original.defect]
  have budget : (c.negative:ℝ)*lowerAmountAt n P+(c.positive:ℝ)*upperAmountAt n P ≤ (cost:ℝ) := by
    rw [ln,lp]
    have step := mul_le_mul_of_nonneg_left paid (show (0:ℝ) ≤ n/d^2 by positivity)
    have rate := mul_le_mul_of_nonneg_right actual
      (show 0 ≤ (n:ℝ)*(rem:ℝ) by exact mul_nonneg (Nat.cast_nonneg n) ((Rat.cast_pos (K:=ℝ)).mpr remaining).le)
    change _ ≤ ((W*(n*rem):ℚ):ℝ)
    push_cast
    calc
      _ = n/d^2*((c.negative:ℝ)*negCondVariance P+(c.positive:ℝ)*posCondVariance P) := by ring
      _ ≤ n/d^2*(rem:ℝ) := step
      _ = 1/d^2*(n*(rem:ℝ)) := by ring
      _ ≤ _ := rate
  let cn := c.negative
  let cp := c.positive
  have cr : 0 < (cost:ℝ) := by exact_mod_cast cost0
  have triangle : lowerAmountAt n P/(cost/cn:ℚ) + upperAmountAt n P/(cost/cp:ℚ) ≤ (1:ℝ) := by
    push_cast
    rw [div_div_eq_mul_div,div_div_eq_mul_div,← add_div,div_le_iff₀ cr]
    linarith only [budget]
  have lterm := div_le_div_of_nonneg_left ln0
    (show (0:ℝ) < ((cost/cn:ℚ):ℝ) by exact_mod_cast div_pos cost0 n0) ((Rat.cast_le (K:=ℝ)).mpr lower)
  have q := div_le_div_of_nonneg_left lp0
    (show (0:ℝ) < ((cost/cp:ℚ):ℝ) by exact_mod_cast div_pos cost0 p0) ((Rat.cast_le (K:=ℝ)).mpr upper)
  have sum := (add_le_add lterm q).trans triangle
  refine ⟨lo0,hi0,ln0,lp0,sum,?_⟩
  let M := max lo hi
  have L : (0:ℝ) < lo := by exact_mod_cast lo0
  have R : (0:ℝ) < hi := by exact_mod_cast hi0
  have m0 : (0:ℝ) ≤ M := L.le.trans ((Rat.cast_le (K:=ℝ)).mpr (le_max_left lo hi))
  have both := mul_le_mul_of_nonneg_right sum m0
  have lterm := mul_le_mul_of_nonneg_left ((Rat.cast_le (K:=ℝ)).mpr (le_max_left lo hi)) (div_nonneg ln0 L.le)
  have p := mul_le_mul_of_nonneg_left ((Rat.cast_le (K:=ℝ)).mpr (le_max_right lo hi)) (div_nonneg lp0 R.le)
  rw [div_mul_cancel₀ _ L.ne'] at lterm
  rw [div_mul_cancel₀ _ R.ne'] at p
  rw [add_mul,one_mul] at both
  exact (add_le_add lterm p).trans both

end Sharp.ClusterSide
