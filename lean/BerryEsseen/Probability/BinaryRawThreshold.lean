module

public import BerryEsseen.Analysis.BinomialSecondOrder

/-! # Finite binomial comparison at the original raw threshold -/

@[expose] public section

noncomputable section

open Set

namespace BerryEsseen

/-- The floor in the original count coordinate selects the atom to the left
of the normalized threshold, including equality at a jump. -/
theorem exists_central_atom_interval_of_bounded_raw_threshold {p H : ℝ} {n : ℕ}
    (hp : p ∈ Icc (1/5 : ℝ) (4/5)) (hn : 5 ≤ n) (hH : |H| ≤ 2) :
    ∃ k : ℕ, |(k:ℝ)-(n:ℝ)*p| ≤ 2 ∧ H / Real.sqrt (n:ℝ) ∈
      Ico (bernoulliSumAtom p n k) (bernoulliSumAtom p n (k+1)) := by
  let v := p*(1-p)
  have hv : 0 < v := mul_pos (by linarith [hp.1]) (by linarith [hp.2])
  have hroot : Real.sqrt v ≤ 1/2 := (Real.sqrt_le_left (by norm_num)).mpr (by
    dsimp [v]; nlinarith only [sq_nonneg (p-1/2)])
  have hshift : |H*Real.sqrt v| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (mul_le_mul hH hroot (Real.sqrt_nonneg _) (by norm_num)).trans_eq (by norm_num)
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hnp : 1 ≤ (n:ℝ)*p :=
    (show (1:ℝ) ≤ 5*(1/5) by norm_num).trans (mul_le_mul
      (by exact_mod_cast (show 5 ≤ n by omega)) hp.1 (by norm_num) hn'.le)
  let z := (n:ℝ)*p+H*Real.sqrt v
  have hz : 0 ≤ z := by dsimp [z]; linarith only [hnp,(abs_le.mp hshift).1]
  let k := ⌊z⌋₊
  have hl : (k:ℝ) ≤ z := Nat.floor_le hz
  have hu : z < (k:ℝ)+1 := Nat.lt_floor_add_one z
  dsimp only [z] at hl hu
  have hk : |(k:ℝ)-(n:ℝ)*p| ≤ 2 := abs_le.mpr
    ⟨by linarith only [hu,(abs_le.mp hshift).1],by linarith only [hl,(abs_le.mp hshift).2]⟩
  refine ⟨k,hk,?_⟩
  have hsn := Real.sqrt_pos.mpr hn'
  have hsv := Real.sqrt_pos.mpr hv
  have heq : H/Real.sqrt (n:ℝ) = H*Real.sqrt v/(Real.sqrt (n:ℝ)*Real.sqrt v) := by
    field_simp [hsn.ne',hsv.ne']
  rw [heq]
  unfold bernoulliSumAtom
  rw [Real.sqrt_mul hn'.le]
  constructor
  · exact div_le_div_of_nonneg_right (by linarith only [hl]) (mul_pos hsn hsv).le
  · apply div_lt_div_of_pos_right _ (mul_pos hsn hsv)
    push_cast
    linarith only [hu]

/-- A bounded raw threshold of a binary sum selects the closed-CDF atom
immediately to its left. The integer floor also selects the atom itself
at a jump, which is needed for the positive closed-CDF score. -/
theorem binary_score_lt_of_bounded_raw_threshold {p H : ℝ} {n : ℕ}
    (hp : p ∈ Icc (1/5 : ℝ) (4/5)) (hn : 1000000 ≤ n) (hH : |H| ≤ 2) :
    Mixture.positiveCdfScore (standardizedBernoulli p ⟨by linarith [hp.1], by linarith [hp.2]⟩)
      n (H / Real.sqrt (n : ℝ)) < esseenConstant - (1/500 : ℝ)/(n : ℝ) := by
  obtain ⟨k,hk,interval⟩ := exists_central_atom_interval_of_bounded_raw_threshold hp (by omega : 5 ≤ n) hH
  exact positiveCdfScore_standardizedBernoulli_lt_on_Ico hp hn hk interval

end BerryEsseen
