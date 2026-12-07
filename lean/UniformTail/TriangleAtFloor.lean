module

public import UniformTail.WeightedNoise

/-! At the new sample floor M the remaining defect is bounded by A-Mb.
Checking the two rounded intercepts against that quantity directly gives
the smaller triangle, including when the two intercepts were rounded up. -/

@[expose] public section
open Real MeasureTheory BerryEsseen Sharp.IidCounts Sharp.ClusterSide
namespace Sharp.UniformTail

theorem triangle_of_prices {K l r a b L U : ℝ} (pos : 0 < K) (la : 0 < a) (rb : 0 < b)
    (left : K ≤ l*a) (right : K ≤ r*b) (hl : 0 ≤ L) (hu : 0 ≤ U) (cost : l*L+r*U ≤ K) :
    L/a+U/b ≤ 1 := by
  have lp : L/a*K ≤ l*L := by
    rw [div_mul_eq_mul_div,div_le_iff₀ la]
    linarith only [mul_le_mul_of_nonneg_left left hl]
  have rp : U/b*K ≤ r*U := by
    rw [div_mul_eq_mul_div,div_le_iff₀ rb]
    linarith only [mul_le_mul_of_nonneg_left right hu]
  apply (mul_le_mul_iff_left₀ pos).mp
  linarith only [lp,rp,cost]

def interceptCheck (M : ℕ) (s : StripData) (a : Geometry) (A lower upper : ℚ) : Bool :=
  let c := s.prices a
  let K := s.weightCap a*(A-M*c.base)
  decide (0 ≤ c.base ∧ 0 < K ∧ 0 < lower ∧ 0 < upper ∧ K ≤ c.negative*lower ∧ K ≤ c.positive*upper)

theorem triangle_at_floor {M n : ℕ} (hn : M ≤ n) {P : ProbabilityMeasure ℝ} (law : StandardizedLaw P)
    {g : BoundedSupportGap P} {s : StripData} {a : Geometry} (geometry : FinalGeometry g s a)
    (cap : (s.next a).theta < 1) {A lower upper : ℚ} (defect : (n:ℝ)*supportGapDefect P ≤ (A:ℝ))
    (ok : interceptCheck M s a A lower upper) :
    lowerAmountAt n P/(lower:ℝ)+upperAmountAt n P/(upper:ℝ) ≤ 1 := by
  obtain ⟨base,positive,lo,hi,left,right⟩ := of_decide_eq_true ok
  let K : ℝ := (s.weightCap a:ℝ)*((A:ℝ)-(M:ℝ)*(s.prices a).base)
  have kp : 0 < K := by dsimp only [K]; exact_mod_cast positive
  have l : K ≤ (s.prices a).negative*(lower:ℝ) := by dsimp only [K]; exact_mod_cast left
  have r : K ≤ (s.prices a).positive*(upper:ℝ) := by dsimp only [K]; exact_mod_cast right
  have paid := weighted_noise law geometry cap defect
  have scale := ((Rat.cast_pos (K:=ℝ)).mpr (geometry.scale law cap).1).le
  have min := mul_le_mul_of_nonneg_right (by exact_mod_cast hn : (M:ℝ) ≤ n) ((Rat.cast_nonneg (K:=ℝ)).mpr base)
  have actual := paid.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left min _) scale)
  have prob := law.real_positive_weight_mem_Ioo
  change p P ∈ Set.Ioo (0:ℝ) 1 at prob
  have hl : 0 ≤ lowerAmountAt n P := mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr prob.2.le))
    (integral_nonneg (fun x => sq_nonneg x))
  have hu : 0 ≤ upperAmountAt n P := mul_nonneg (mul_nonneg (Nat.cast_nonneg n) prob.1.le)
    (integral_nonneg (fun x => sq_nonneg x))
  exact triangle_of_prices kp ((Rat.cast_pos (K:=ℝ)).mpr lo) ((Rat.cast_pos (K:=ℝ)).mpr hi)
    l r hl hu actual

end Sharp.UniformTail
#print axioms Sharp.UniformTail.triangle_at_floor
