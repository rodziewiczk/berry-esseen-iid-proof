module

public import integration.FixedIndexQuadratic

/-! A conservation record at floor N bounds nD by N times its recorded
defect. The two threshold endpoints describe the raw H at the actual n.
Reusing the fixed-index checker requires rescaling just the defect field. -/

@[expose] public section
open Real MeasureTheory BerryEsseen Sharp.ConservationBudget
namespace Sharp.UniformTail

def atActual (b : Bounds) (N n : ℕ) : Bounds :=
  {b with defect := (N:ℚ)*b.defect/n}

theorem scaled_iff {N n : ℕ} (hn : 0 < n) (b : Bounds) (D H : ℝ) :
    (atActual b N n).Contains D H ↔
      (n:ℝ)*D ≤ (N:ℝ)*(b.defect:ℝ) ∧ -(b.minus:ℝ) ≤ H ∧ H ≤ (b.plus:ℝ) := by
  dsimp only [atActual,Bounds.Contains]
  push_cast
  rw [le_div_iff₀ (Nat.cast_pos.mpr hn),mul_comm D]

theorem unscaled {N n : ℕ} (hN : 0 < N) (hn : N ≤ n) {b : Bounds} {D H : ℝ} (hd : 0 ≤ D)
    (bound : (atActual b N n).Contains D H) : b.Contains D H := by
  obtain ⟨scaled,lo,hi⟩ := (scaled_iff (hN.trans_le hn) b D H).mp bound
  have cmp := mul_le_mul_of_nonneg_right (by exact_mod_cast hn : (N:ℝ) ≤ n) hd
  exact ⟨(mul_le_mul_iff_right₀ (Nat.cast_pos.mpr hN : (0:ℝ) < N)).mp (cmp.trans scaled),lo,hi⟩

private theorem peak_rescale {N n : ℕ} (hn : 0 < n) (b : Bounds) :
    (997/15000)*(n:ℚ)*(atActual b N n).defect = (997/15000)*(N:ℚ)*b.defect := by
  unfold atActual
  dsimp only
  field_simp [(Nat.cast_ne_zero.mpr hn.ne' : (n:ℚ) ≠ 0)]

theorem check_first_actual {N n : ℕ} (hN : 0 < N) (hn : N ≤ n) {b : Bounds} {r : ℚ}
    (hr : 0 ≤ r) {neg : Bool} {q : ThresholdQuadratic} (valid : b.checkFirstAt N r neg q) :
    (atActual b N n).checkFirstAt n r neg q := by
  obtain ⟨curv,ok⟩ := Bool.and_eq_true_iff.mp valid
  apply Bool.and_eq_true_iff.mpr ⟨curv,?_⟩
  cases h : q.nonnegativePart 0 none with
  | none => rfl
  | some box =>
    rw [h] at ok
    obtain ⟨lo,hi,license,price⟩ := of_decide_eq_true ok
    apply decide_eq_true
    refine ⟨lo,hi,license.trans_le ?_,?_⟩
    · exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn) (mul_nonneg (by norm_num) hr)
    · simpa only [peak_rescale (hN.trans_le hn)] using price

theorem check_next_actual {N n : ℕ} (hN : 0 < N) (hn : N ≤ n) {b prev : Bounds}
    {neg : Bool} {q : ThresholdQuadratic} (valid : b.checkNextAt N prev neg q) :
    (atActual b N n).checkNextAt n (atActual prev N n) neg q := by
  obtain ⟨curv,ok⟩ := Bool.and_eq_true_iff.mp valid
  apply Bool.and_eq_true_iff.mpr ⟨curv,?_⟩
  have span : (atActual prev N n).magnitudeRange neg = prev.magnitudeRange neg := rfl
  simp only [span]
  cases h : q.nonnegativePart (prev.magnitudeRange neg).lo (some (prev.magnitudeRange neg).hi) with
  | none => rfl
  | some box =>
    rw [h] at ok
    obtain ⟨lo,hi,how⟩ := of_decide_eq_true ok
    apply decide_eq_true
    refine ⟨lo,hi,?_⟩
    rcases how with old | peak
    · exact Or.inl (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left old (Nat.cast_nonneg N)) (Nat.cast_nonneg n))
    · exact Or.inr (by simpa only [peak_rescale (hN.trans_le hn)] using peak)

end Sharp.UniformTail
#print axioms Sharp.UniformTail.check_next_actual
