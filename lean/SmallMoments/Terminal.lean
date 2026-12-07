module

public import SmallMoments.TargetWindow

/-! A moment partition and the comparison on its bounded threshold window
suffice for an unconditional bound on the optimal constant. -/

@[expose] public section
noncomputable section
open MeasureTheory
namespace Sharp.SmallMoments.Target
open BerryEsseen

def holdsOn (q : Target) (box : Box) : Prop :=
  ∀ (P : ProbabilityMeasure ℝ), StandardizedLaw P →
    box.contains (∫ x : ℝ, x^3 ∂(P:Measure ℝ)) (thirdAbsoluteMoment P) →
    ∀ t : ℝ, (q.L:ℝ) < t → t ≤ (q.H:ℝ) →
      rawSumCDF P q.n t - gaussianCDF (t / Real.sqrt q.n) ≤ (q.k:ℝ) * thirdAbsoluteMoment P

def fullBox (c : ℤ) : Box := ⟨-(10000*c),10000*c,10000,10000*c⟩

theorem upper (q : Target) (v : q.valid = true)
    (boxes : ℕ → Box) (count : ℕ) (tree : Cover)
    (covered : tree.check boxes count (fullBox q.cap) = true)
    (verified : ∀ i < count, q.holdsOn (boxes i)) :
    optimalConstant q.n ≤ (q.k:ℝ)*Real.sqrt q.n := by
  have hn : 0 < q.n := (of_decide_eq_true v).1
  apply (fixedIndexUpperBound_iff_optimalConstant_le q.n hn _).mp
  apply (fixedIndexUpperBound_iff_positive q.n _).mpr
  intro P hp z
  let s := Real.sqrt (q.n:ℝ)
  let t := z*s
  let g := ∫ x : ℝ, x^3 ∂(P:Measure ℝ)
  let r := thirdAbsoluteMoment P
  have spos : 0 < s := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have changeUnits : t/s = z := by dsimp [t]; exact mul_div_cancel_right₀ _ spos.ne'
  have hCDF := closedCDF_normalizedSumLaw_raw P q.n hn t
  change closedCDF (normalizedSumLaw P q.n) (t/s) = rawSumCDF P q.n t at hCDF
  rw [changeUnits] at hCDF
  have needed : rawSumCDF P q.n t - gaussianCDF (t/s) ≤ (q.k:ℝ)*r := by
    by_cases out : (q.cap:ℝ) ≤ r ∨ t ≤ (q.L:ℝ) ∨ (q.H:ℝ) ≤ t
    · exact q.outside v hp out
    push Not at out
    have low := hp.thirdAbsoluteMoment_ge_one
    have skew : |g| ≤ r := by
      calc |g| ≤ ∫ x : ℝ, |x^3| ∂(P:Measure ℝ) := abs_integral_le_integral_abs
           _ = r := by simp [r,thirdAbsoluteMoment,abs_pow]
    have entire : (fullBox q.cap).contains g r := by
      dsimp [fullBox,Box.contains,momentUnits]; push_cast
      change 1 ≤ r at low
      constructor
      · constructor <;> linarith [(abs_le.mp skew).1,(abs_le.mp skew).2,out.1]
      · constructor <;> linarith [out.1]
    obtain ⟨i,hi,inside⟩ := tree.sound boxes count (thirdAbsoluteMoment_nonneg P)
      (signed_moment_envelope hp) entire covered
    exact verified i hi P hp inside t out.2.1 out.2.2.le
  rw [changeUnits] at needed
  rw [hCDF]
  change _ ≤ (q.k:ℝ)*s*r/s
  rw [mul_right_comm, mul_div_cancel_right₀ _ spos.ne']
  exact needed

def two : Target := ⟨2,2/7,1414213/1000000,1414214/1000000,-4,2,5⟩
def three : Target := ⟨3,59/250,1732050/1000000,1732051/1000000,-4,2,5⟩
def four : Target := ⟨4,40969/200000,2,2,-4,2,5⟩

theorem two_valid : two.valid = true := by decide +kernel
theorem three_valid : three.valid = true := by decide +kernel
theorem four_valid : four.valid = true := by decide +kernel

def five : Target := ⟨5,183223/1000000,2236067/1000000,2236068/1000000,-5,3,6⟩

theorem five_valid : five.valid = true := by decide +kernel

theorem five_comparison : (five.k:ℝ)*Real.sqrt five.n < (4097/10000 : ℝ) := by
  have root := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  norm_num [five]
  nlinarith only [root, Real.sqrt_nonneg (5:ℝ)]

end Sharp.SmallMoments.Target
