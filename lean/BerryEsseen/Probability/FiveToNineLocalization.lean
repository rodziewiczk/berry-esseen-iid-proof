module

public import BerryEsseen.Probability.FiniteSupportFourier
public import BerryEsseen.Probability.FifthIndexCorner
public import BerryEsseen.Probability.CountCellCertificate
public import BerryEsseen.Probability.SupportGapDefect
public import BerryEsseen.Probability.SmoothingRecurrence

/-!
# Strict `4097 / 10000` Optimizer Localization and Actual Defect-Inward Bridge (`5 ≤ n ≤ 9`)

Provides the exact analytic localization and common-marginal bridge lemmas needed to prove the
unconditional strict bounds `optimalConstant n < 4097 / 10000 < esseenConstant` across `5 ≤ n ≤ 9`
(`Proposition j:finite:numerical539`, `main.tex` lines 2905–3158) with zero bounded-support,
atomlessness, higher-moment, or `Shevtsova 2013` hypotheses:

1. **Strict `4097 / 10000` Support-Row Soundness (`checkDirectSupportRowMesh_sound_of_ge_4097`):**
   Strengthens `checkDirectSupportRowMesh_sound` from `optimalConstant (n - 1) ≤ esseenConstant < optimalConstant n`
   to `optimalConstant (n - 1) ≤ 4097 / 10000 ≤ optimalConstant n` (choosing `A = 4097 / 10000` in
   `direct_gaussian_support_abs_lt`, since `checkDirectSupportRowWithBounds` already evaluates at
   `c = 819 / 2000 < 4097 / 10000`).
2. **Strict `4097 / 10000` Optimizer `ρ`-, Support-, Scale-, and Corner-Localizations (`5 ≤ n ≤ 9`):**
   - `optimalConstant_le_501_div_1000_of_pred_le_4097`: via `optimalConstant_le_smoothing_recurrence`,
     `optimalConstant (n - 1) ≤ 4097 / 10000` (`5 ≤ n`) entails `optimalConstant n ≤ 501 / 1000`.
   - `n5_optimizer_localization_of_ge_4097`: confines any attaining `(P, H)` at `n = 5` under
     `optimalConstant 4 ≤ 4097 / 10000 ≤ optimalConstant 5` to `thirdAbsoluteMoment P < 6 / 5`,
     the 4-strip `SupportRows` step table `[(11/10, 11/5), (23/20, 47/20), (237/200, 49/20), (6/5, 99/40)]`,
     and `¬ (477 / 400 ≤ thirdAbsoluteMoment P ∧ 17 / 50 ≤ signedSecondMoment P)` (via `FifthIndexCorner`).
   - `n6_to_9_optimizer_localization_of_ge_4097`: confines any attaining `(P, H)` at `6 ≤ n ≤ 9` under
     `optimalConstant (n - 1) ≤ 4097 / 10000 ≤ optimalConstant n` to `thirdAbsoluteMoment P < 237 / 200`
     and the 3-strip `SupportRows` step table `[(11/10, 23/10), (23/20, 12/5), (237/200, 5/2)]`.
3. **Universal Sign-Mass and Conditional-Variance Root Box (`signMass_and_noiseVariance_root_bounds`):**
   For every `StandardizedLaw P` (retaining arbitrary zero atoms `P {0} ≥ 0`) with
   `thirdAbsoluteMoment P ≤ r_cap ≤ 6 / 5`, proves
   `p ∈ [11261 / (25000 * r_cap^2), 1 - 11261 / (25000 * r_cap^2)]` and `s₀, s₁ ∈ [0, 1 / 2]`.
4. **Actual Support-Gap Defect to Inward-Width Bridge (`exists_inward_bounds_with_supportGapDefect`):**
   For **every** `StandardizedLaw P` (both `0 ∈ supp P` via `a₀ = p, a₁ = q` and `0 ∉ supp P` via
   the unique zero-crossing `BoundedSupportGap P`), constructs `a₀ ∈ [0, p]` and `a₁ ∈ [0, q]`
   satisfying a.e. sign-noise inward bounds together with both `physical_defect_halfplane` and
   `physical_defect_sharp_scalar` at `D = supportGapDefect P`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace BerryEsseen

/-! ## 1. Strict `4097 / 10000` Support-Row Wrapper (`checkDirectSupportRowMesh_sound_of_ge_4097`) -/

private theorem checkDirectScaleExcess91Nat_sound_loc {n : Nat}
    (h : checkDirectScaleExcess91Nat n = true) :
    2 ≤ n ∧ supportScaleExcess (n : ℝ) ≤ (91 / 1000 : ℝ) := by
  unfold checkDirectScaleExcess91Nat at h
  rw [Bool.and_eq_true] at h
  have hn2 : 2 ≤ n := Nat.le_of_ble_eq_true h.1
  have hnat : 1000000 * (n * (n * n)) ≤ (n - 1) * ((1000 * n + 591) * (1000 * n + 591)) :=
    Nat.le_of_ble_eq_true h.2
  have hnR1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hnR_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hnm1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hreal :
      (1000000 : ℝ) * ((n : ℝ) * ((n : ℝ) * (n : ℝ))) ≤
        ((n : ℝ) - 1) * ((1000 * (n : ℝ) + 591) * (1000 * (n : ℝ) + 591)) := by
    have h0 :
        ((1000000 * (n * (n * n)) : ℕ) : ℝ) ≤
          (((n - 1) * ((1000 * n + 591) * (1000 * n + 591)) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    push_cast [Nat.cast_sub (by omega : 1 ≤ n)] at h0
    exact h0
  have hsq_le :
      (supportScale (n : ℝ)) ^ 2 ≤ ((1000 * (n : ℝ) + 591) / (1000 * (n : ℝ))) ^ 2 := by
    rw [supportScale_sq hnR1, div_pow, div_le_div_iff₀ hnm1_pos (by positivity)]
    linarith
  have hsn_le :
      supportScale (n : ℝ) ≤ (1000 * (n : ℝ) + 591) / (1000 * (n : ℝ)) := by
    have hpos_rhs : 0 ≤ (1000 * (n : ℝ) + 591) / (1000 * (n : ℝ)) := by positivity
    nlinarith [supportScale_pos hnR1]
  refine ⟨hn2, ?_⟩
  unfold supportScaleExcess
  have hmul := mul_le_mul_of_nonneg_left hsn_le hnR_pos.le
  have hcancel : (n : ℝ) * ((1000 * (n : ℝ) + 591) / (1000 * (n : ℝ))) = (n : ℝ) + 591 / 1000 := by
    field_simp [hnR_pos.ne']
  rw [hcancel] at hmul
  linarith

private theorem checkDirectBetaCapNat_sound_loc {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {r b : URat} (h : checkDirectBetaCapNat r b = true)
    (hρ : thirdAbsoluteMoment P ≤ r.toReal) :
    r.valid = true ∧ b.valid = true ∧ |signedSecondMoment P| ≤ b.toReal := by
  unfold checkDirectBetaCapNat at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨hr_val, hb_val⟩, hblt1⟩, hgap_nat⟩
  have hb_lt1 : b.toReal < 1 := by
    have hlt := URat.toReal_lt_of_ltVal hb_val (by decide) hblt1
    simpa [URat.toReal] using hlt
  have hb_mem : b.toReal ∈ Ico (0 : ℝ) 1 := ⟨b.toReal_nonneg, hb_lt1⟩
  have hbn_lt_bd : b.num < b.den := by
    change Nat.ble (b.num * 1 + 1) (1 * b.den) = true at hblt1
    have h0 := Nat.le_of_ble_eq_true hblt1
    omega
  have hbn2_le : b.num * b.num ≤ b.den * b.den := Nat.mul_le_mul hbn_lt_bd.le hbn_lt_bd.le
  have hnat := Nat.le_of_ble_eq_true hgap_nat
  have hstrict_nat :
      r.num * r.num * (b.den * b.den) * (b.den * b.den - b.num * b.num) <
        r.den * r.den * ((b.den * b.den + b.num * b.num) * (b.den * b.den + b.num * b.num)) := by
    change Nat.mul _ _ + 1 ≤ _ at hnat
    simpa [Nat.mul_eq, Nat.add_eq, Nat.sub_eq] using hnat
  have hstrict_real :
      (r.num : ℝ) * (r.num : ℝ) * ((b.den : ℝ) * (b.den : ℝ)) *
          ((b.den : ℝ) * (b.den : ℝ) - (b.num : ℝ) * (b.num : ℝ)) <
        (r.den : ℝ) * (r.den : ℝ) *
          (((b.den : ℝ) * (b.den : ℝ) + (b.num : ℝ) * (b.num : ℝ)) *
            ((b.den : ℝ) * (b.den : ℝ) + (b.num : ℝ) * (b.num : ℝ))) := by
    have h0 :
        (((r.num * r.num * (b.den * b.den) * (b.den * b.den - b.num * b.num)) : ℕ) : ℝ) <
          (((r.den * r.den * ((b.den * b.den + b.num * b.num) *
            (b.den * b.den + b.num * b.num))) : ℕ) : ℝ) := by
      exact_mod_cast hstrict_nat
    push_cast [Nat.cast_sub hbn2_le] at h0
    exact h0
  have hrd_pos : (0 : ℝ) < (r.den : ℝ) := r.den_pos_of_valid hr_val
  have hbd_pos : (0 : ℝ) < (b.den : ℝ) := b.den_pos_of_valid hb_val
  have hgap : r.toReal ^ 2 * (1 - b.toReal ^ 2) < (1 + b.toReal ^ 2) ^ 2 := by
    unfold URat.toReal
    have hden_pos : 0 < (r.den : ℝ) ^ 2 * (b.den : ℝ) ^ 4 := by positivity
    rw [show ((r.num : ℝ) / (r.den : ℝ)) ^ 2 * (1 - ((b.num : ℝ) / (b.den : ℝ)) ^ 2) =
        ((r.num : ℝ) * (r.num : ℝ) * ((b.den : ℝ) * (b.den : ℝ)) *
          ((b.den : ℝ) * (b.den : ℝ) - (b.num : ℝ) * (b.num : ℝ))) /
          ((r.den : ℝ) ^ 2 * (b.den : ℝ) ^ 4) by field_simp [hrd_pos.ne', hbd_pos.ne']]
    rw [show (1 + ((b.num : ℝ) / (b.den : ℝ)) ^ 2) ^ 2 =
        ((r.den : ℝ) * (r.den : ℝ) *
          (((b.den : ℝ) * (b.den : ℝ) + (b.num : ℝ) * (b.num : ℝ)) *
            ((b.den : ℝ) * (b.den : ℝ) + (b.num : ℝ) * (b.num : ℝ)))) /
          ((r.den : ℝ) ^ 2 * (b.den : ℝ) ^ 4) by field_simp [hrd_pos.ne', hbd_pos.ne']]
    exact div_lt_div_of_pos_right hstrict_real hden_pos
  exact ⟨hr_val, hb_val, (hP.abs_signedSecondMoment_lt_of_rho_le hρ hb_mem hgap).le⟩

/-- Companion soundness theorem for `checkDirectSupportRowMesh` at the `4097 / 10000` threshold:
under `optimalConstant (n - 1) ≤ 4097 / 10000 ≤ optimalConstant n` (taking `A = 4097 / 10000`
and using `c = 819 / 2000 < 4097 / 10000`), every `y ∈ (P : Measure ℝ).support` satisfies
`|y| < (R40 : ℝ) / 40`. -/
theorem checkDirectSupportRowMesh_sound_of_ge_4097
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {m n R40 H0 : Nat} {r b : URat} {H : ℝ}
    (hcheck : checkDirectSupportRowMesh m n r b R40 H0 = true)
    (hA : optimalConstant (n - 1) ≤ (4097 / 10000 : ℝ))
    (hC : (4097 / 10000 : ℝ) ≤ optimalConstant n)
    (hmax : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n)
    (hρ : thirdAbsoluteMoment P ≤ r.toReal)
    {y : ℝ} (hy : y ∈ (P : Measure ℝ).support) :
    |y| < (R40 : ℝ) / 40 := by
  unfold checkDirectSupportRowMesh at hcheck
  cases hbnds : evalDirectSupportBoundsMesh m n R40 H0 with
  | none => rw [hbnds] at hcheck; cases hcheck
  | some pairU =>
    rcases pairU with ⟨Upos, Uneg⟩
    rw [hbnds] at hcheck
    obtain ⟨hn2, hR_ge1, hUpos, hUneg⟩ := evalDirectSupportBoundsMesh_sound hbnds
    unfold checkDirectSupportRowWithBounds at hcheck
    dsimp only at hcheck
    simp only [Bool.and_eq_true] at hcheck
    rcases hcheck with ⟨⟨⟨hex_b, hbeta_b⟩, _⟩, ⟨⟨⟨⟨⟨⟨hQ_b, hQ1_b⟩, hQ2_b⟩, hL_b⟩, hL1_b⟩, hmpos_b⟩, hmneg_b⟩⟩
    obtain ⟨_, he_le⟩ := checkDirectScaleExcess91Nat_sound_loc hex_b
    obtain ⟨hr_val, hb_val, hb_cap⟩ := checkDirectBetaCapNat_sound_loc hP hbeta_b hρ
    let R : ℝ := (R40 : ℝ) / 40
    let c : ℝ := 819 / 2000
    let e : ℝ := 91 / 1000
    have hc_pos : 0 < c := by norm_num [c]
    have hc_le : c ≤ optimalConstant n := by dsimp [c]; linarith
    have hc_curv : (1 / 5 : ℝ) - 3 * c < 0 := by norm_num [c]
    have hrI := DInterval.mem_ofURat hr_val
    have hbI := DInterval.mem_ofURat hb_val
    have hRI : (DInterval.ofURat ⟨R40, 40⟩).mem R := by
      simpa [URat.toReal, R] using DInterval.mem_ofURat (q := ⟨R40, 40⟩) rfl
    have hcI : (DInterval.ofURat ⟨819, 2000⟩).mem c := by
      have hm := DInterval.mem_ofURat (q := ⟨819, 2000⟩) (by decide)
      have heq : (⟨819, 2000⟩ : URat).toReal = c := by unfold URat.toReal; norm_num [c]
      rwa [heq] at hm
    have heI : (DInterval.ofURat ⟨91, 1000⟩).mem e := by
      have hm := DInterval.mem_ofURat (q := ⟨91, 1000⟩) (by decide)
      have heq : (⟨91, 1000⟩ : URat).toReal = e := by unfold URat.toReal; norm_num [e]
      rwa [heq] at hm
    have h32I : (DInterval.ofURat ⟨3, 2⟩).mem (3 / 2 : ℝ) := by
      have hm := DInterval.mem_ofURat (q := ⟨3, 2⟩) (by decide)
      have heq : (⟨3, 2⟩ : URat).toReal = (3 / 2 : ℝ) := by unfold URat.toReal; norm_num
      rwa [heq] at hm
    have h25I : (DInterval.ofURat ⟨2, 5⟩).mem (2 / 5 : ℝ) := by
      have hm := DInterval.mem_ofURat (q := ⟨2, 5⟩) (by decide)
      have heq : (⟨2, 5⟩ : URat).toReal = (2 / 5 : ℝ) := by unfold URat.toReal; norm_num
      rwa [heq] at hm
    have h12I : (DInterval.ofURat ⟨1, 2⟩).mem (1 / 2 : ℝ) := by
      have hm := DInterval.mem_ofURat (q := ⟨1, 2⟩) (by decide)
      have heq : (⟨1, 2⟩ : URat).toReal = (1 / 2 : ℝ) := by unfold URat.toReal; norm_num
      rwa [heq] at hm
    have hR2 := DInterval.mem_sq hRI
    have hR3 := DInterval.mem_pow hRI 3
    have hQR_mem :
        (DInterval.add
          (DInterval.add
            (DInterval.add (DInterval.neg (DInterval.pow (DInterval.ofURat ⟨R40, 40⟩) 3))
              (DInterval.mul (DInterval.mul (DInterval.ofURat ⟨3, 2⟩) (DInterval.ofURat r))
                (DInterval.sq (DInterval.ofURat ⟨R40, 40⟩))))
            (DInterval.mulNat 3 (DInterval.mul (DInterval.ofURat b) (DInterval.ofURat ⟨R40, 40⟩))))
          (DInterval.mul (DInterval.ofURat r) (DInterval.ofURat ⟨91, 1000⟩))).mem
          (directSupportPolyQ r.toReal b.toReal e R) := by
      have hm := DInterval.mem_add
        (DInterval.mem_add
          (DInterval.mem_add (DInterval.mem_neg hR3) (DInterval.mem_mul (DInterval.mem_mul h32I hrI) hR2))
          (DInterval.mem_mulNat 3 (DInterval.mem_mul hbI hRI)))
        (DInterval.mem_mul hrI heI)
      have heq :
          -(R ^ 3) + (3 / 2 : ℝ) * r.toReal * R ^ 2 + ((3 : Nat) : ℝ) * (b.toReal * R) +
              r.toReal * e =
            directSupportPolyQ r.toReal b.toReal e R := by
        unfold directSupportPolyQ; push_cast; ring
      rwa [heq] at hm
    have hQ1R_mem :
        (DInterval.add
          (DInterval.add (DInterval.neg (DInterval.mulNat 3 (DInterval.sq (DInterval.ofURat ⟨R40, 40⟩))))
            (DInterval.mulNat 3 (DInterval.mul (DInterval.ofURat r) (DInterval.ofURat ⟨R40, 40⟩))))
          (DInterval.mulNat 3 (DInterval.ofURat b))).mem
          (directSupportPolyQ1 r.toReal b.toReal R) := by
      have hm := DInterval.mem_add
        (DInterval.mem_add (DInterval.mem_neg (DInterval.mem_mulNat 3 hR2))
          (DInterval.mem_mulNat 3 (DInterval.mem_mul hrI hRI)))
        (DInterval.mem_mulNat 3 hbI)
      have heq :
          -(((3 : Nat) : ℝ) * R ^ 2) + ((3 : Nat) : ℝ) * (r.toReal * R) + ((3 : Nat) : ℝ) * b.toReal =
            directSupportPolyQ1 r.toReal b.toReal R := by
        unfold directSupportPolyQ1; push_cast; ring
      rwa [heq] at hm
    have hQ2R_mem :
        (DInterval.add (DInterval.neg (DInterval.mulNat 6 (DInterval.ofURat ⟨R40, 40⟩)))
          (DInterval.mulNat 3 (DInterval.ofURat r))).mem
          (directSupportPolyQ2 r.toReal R) := by
      have hm := DInterval.mem_add (DInterval.mem_neg (DInterval.mem_mulNat 6 hRI))
        (DInterval.mem_mulNat 3 hrI)
      have heq : -(((6 : Nat) : ℝ) * R) + ((3 : Nat) : ℝ) * r.toReal =
          directSupportPolyQ2 r.toReal R := by
        unfold directSupportPolyQ2; push_cast; ring
      rwa [heq] at hm
    have hLR_mem := DInterval.mem_add
      (DInterval.mem_mul h25I
        (DInterval.mem_add (DInterval.mem_add (DInterval.mem_divNat hR2 (by decide : 1 ≤ 2)) h12I) heI))
      (DInterval.mem_mul hcI hQ1R_mem)
    have hLR_eq :
        (2 / 5 : ℝ) * (R ^ 2 / ((2 : Nat) : ℝ) + 1 / 2 + e) + c * directSupportPolyQ1 r.toReal b.toReal R =
          directSupportPolyL c r.toReal b.toReal e R := by
      unfold directSupportPolyL; push_cast; rfl
    rw [hLR_eq] at hLR_mem
    have hL1R_mem := DInterval.mem_add (DInterval.mem_mul h25I hRI) (DInterval.mem_mul hcI hQ2R_mem)
    have hL1R_eq :
        (2 / 5 : ℝ) * R + c * directSupportPolyQ2 r.toReal R = directSupportPolyL1 c r.toReal R := rfl
    rw [hL1R_eq] at hL1R_mem
    have hcQR_mem := DInterval.mem_mul hcI hQR_mem
    have hQ_neg : directSupportPolyQ r.toReal b.toReal e R < 0 := by
      have hlt := (SInt.blt_iff_toReal_lt _ _).mp hQ_b
      rw [SInt.toReal_zero] at hlt
      exact hQR_mem.2.trans_lt hlt
    have hQ1_neg : directSupportPolyQ1 r.toReal b.toReal R < 0 := by
      have hlt := (SInt.blt_iff_toReal_lt _ _).mp hQ1_b
      rw [SInt.toReal_zero] at hlt
      exact hQ1R_mem.2.trans_lt hlt
    have hQ2_neg : directSupportPolyQ2 r.toReal R < 0 := by
      have hlt := (SInt.blt_iff_toReal_lt _ _).mp hQ2_b
      rw [SInt.toReal_zero] at hlt
      exact hQ2R_mem.2.trans_lt hlt
    have hL_neg : directSupportPolyL c r.toReal b.toReal e R < 0 := by
      have hlt := (SInt.blt_iff_toReal_lt _ _).mp hL_b
      rw [SInt.toReal_zero] at hlt
      exact hLR_mem.2.trans_lt hlt
    have hL1_neg : directSupportPolyL1 c r.toReal R < 0 := by
      have hlt := (SInt.blt_iff_toReal_lt _ _).mp hL1_b
      rw [SInt.toReal_zero] at hlt
      exact hL1R_mem.2.trans_lt hlt
    have hmpos_neg : Upos.toReal + c * directSupportPolyQ r.toReal b.toReal e R < 0 := by
      have hlt := (SInt.blt_iff_toReal_lt _ _).mp hmpos_b
      rw [SInt.toReal_add, SInt.toReal_zero] at hlt
      linarith [hcQR_mem.2]
    have hmneg_neg : Uneg.toReal + c * directSupportPolyQ r.toReal b.toReal e R < 0 := by
      have hlt := (SInt.blt_iff_toReal_lt _ _).mp hmneg_b
      rw [SInt.toReal_add, SInt.toReal_zero] at hlt
      linarith [hcQR_mem.2]
    exact direct_gaussian_support_abs_lt hP hn2 hA hC hmax hc_pos hc_le hρ hb_cap he_le
      hR_ge1 hQ_neg hQ1_neg hQ2_neg hL_neg hL1_neg hc_curv hUpos hUneg hmpos_neg hmneg_neg hy

/-! ## 2. Scale Cap `optimalConstant n ≤ 501 / 1000` and Strict `4097 / 10000` Localizations -/

/-- One-step smoothing recurrence bound `optimalConstant n ≤ 501 / 1000` whenever `5 ≤ n` and
`optimalConstant (n - 1) ≤ 4097 / 10000` (in fact `< 49 / 100` already at `n = 5`). -/
theorem optimalConstant_le_501_div_1000_of_pred_le_4097
    {n : ℕ} (hn5 : 5 ≤ n) (hA : optimalConstant (n - 1) ≤ (4097 / 10000 : ℝ)) :
    optimalConstant n ≤ (501 / 1000 : ℝ) := by
  have hrec := optimalConstant_le_smoothing_recurrence (n := n) (by omega)
  dsimp only at hrec
  set v : ℝ := ((n - 1 : ℕ) : ℝ)
  have hv_ge4 : (4 : ℝ) ≤ v := by
    dsimp [v]
    exact_mod_cast (by omega : 4 ≤ n - 1)
  have hv_pos : 0 < v := by linarith
  have hn_eq : (n : ℝ) = v + 1 := by
    dsimp [v]
    rw [Nat.cast_sub (by omega : 1 ≤ n)]
    ring
  have hratio_le : (n : ℝ) / v ≤ (5 / 4 : ℝ) := by
    rw [hn_eq, div_le_iff₀ hv_pos]
    linarith
  have hs_le : Real.sqrt ((n : ℝ) / v) ≤ (224 / 200 : ℝ) := by
    have h54 : (5 / 4 : ℝ) ≤ (224 / 200 : ℝ) ^ 2 := by norm_num
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 224 / 200)]
    exact Real.sqrt_le_sqrt (hratio_le.trans h54)
  have hsqrt_v_ge2 : (2 : ℝ) ≤ Real.sqrt v := by
    rw [show (2 : ℝ) = Real.sqrt 4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hv_ge4
  -- Note `√n / (v √v) = √(n / v) / v ≤ (224 / 200) / 4` and `√n / v^2 = √(n / v) / (v √v) ≤ (224 / 200) / 8`.
  have hrew1 : Real.sqrt (n : ℝ) / (15 * (v * Real.sqrt v)) =
      Real.sqrt ((n : ℝ) / v) / (15 * v) := by
    rw [Real.sqrt_div (Nat.cast_nonneg n)]
    field_simp [hv_pos.ne', (Real.sqrt_pos.mpr hv_pos).ne']
  have hrew2 : 2 * Real.sqrt (n : ℝ) / (25 * v ^ 2) =
      2 * Real.sqrt ((n : ℝ) / v) / (25 * (v * Real.sqrt v)) := by
    rw [Real.sqrt_div (Nat.cast_nonneg n)]
    field_simp [hv_pos.ne', (Real.sqrt_pos.mpr hv_pos).ne']
    exact Real.sq_sqrt hv_pos.le
  rw [hrew1, hrew2] at hrec
  have ht0 :
      Real.sqrt ((n : ℝ) / v) * optimalConstant (n - 1) ≤ (224 / 200 : ℝ) * (4097 / 10000) := by
    rcases le_or_gt 0 (optimalConstant (n - 1)) with hC_nn | hC_neg
    · exact mul_le_mul hs_le hA hC_nn (by norm_num)
    · exact (mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _) hC_neg.le).trans (by norm_num)
  have ht1 : Real.sqrt ((n : ℝ) / v) / (15 * v) ≤ (224 / 200 : ℝ) / (15 * 4) := by
    exact div_le_div₀ (by norm_num) hs_le (by norm_num) (by linarith)
  have hv_sqrt_ge8 : (8 : ℝ) ≤ v * Real.sqrt v := by nlinarith
  have ht2 : 2 * Real.sqrt ((n : ℝ) / v) / (25 * (v * Real.sqrt v)) ≤
      2 * (224 / 200 : ℝ) / (25 * 8) := by
    exact div_le_div₀ (by norm_num) (by linarith) (by norm_num) (by linarith)
  linarith

private theorem ae_abs_le_of_support_lt {P : ProbabilityMeasure ℝ} {R : ℝ}
    (h : ∀ y ∈ (P : Measure ℝ).support, |y| < R) :
    ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ R := by
  have hae_supp : ∀ᵐ x ∂(P : Measure ℝ), x ∈ (P : Measure ℝ).support := by
    rw [ae_iff]
    exact Measure.measure_compl_support
  filter_upwards [hae_supp] with x hx
  exact (h x hx).le

private theorem cantelli_threshold_lt_of_sq {n : ℕ} {c : ℝ} (hc : 0 < c)
    (hsq : (5420 / 4097 : ℝ) ^ 2 * (n : ℝ) < c ^ 2) :
    (5420 / 4097 : ℝ) * Real.sqrt (n : ℝ) < c := by
  have hsq_lhs : ((5420 / 4097 : ℝ) * Real.sqrt (n : ℝ)) ^ 2 =
      (5420 / 4097 : ℝ) ^ 2 * (n : ℝ) := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  have hsum_pos : 0 < c + (5420 / 4097 : ℝ) * Real.sqrt (n : ℝ) := by positivity
  have hprod :
      0 < (c - (5420 / 4097 : ℝ) * Real.sqrt (n : ℝ)) *
            (c + (5420 / 4097 : ℝ) * Real.sqrt (n : ℝ)) := by
    have hexp :
        (c - (5420 / 4097 : ℝ) * Real.sqrt (n : ℝ)) *
            (c + (5420 / 4097 : ℝ) * Real.sqrt (n : ℝ)) =
          c ^ 2 - ((5420 / 4097 : ℝ) * Real.sqrt (n : ℝ)) ^ 2 := by ring
    rw [hexp, hsq_lhs]
    linarith
  exact sub_pos.mp (pos_of_mul_pos_left hprod hsum_pos.le)

private theorem supTailN5To9A_stepR_loc :
    allBoolList (checkStepRadiusTable supportTailRowsN5To9A) supTailN5To9ACover.strips = true := by
  prawitz_kernel_rfl

private theorem supTailN5To9B_constR_loc :
    allBoolList (fun s => s.R.valid && URat.leVal ⟨31, 5⟩ s.R) supTailN5To9BCover.strips = true := by
  prawitz_kernel_rfl

private theorem supTailN5To9C_constR_loc :
    allBoolList (fun s => s.R.valid && URat.leVal ⟨33, 5⟩ s.R) supTailN5To9CCover.strips = true := by
  prawitz_kernel_rfl

private theorem supTailN5To9D_constR_loc :
    allBoolList (fun s => s.R.valid && URat.leVal ⟨7, 1⟩ s.R) supTailN5To9DCover.strips = true := by
  prawitz_kernel_rfl

private theorem supTailN5To9E_constR_loc :
    allBoolList (fun s => s.R.valid && URat.leVal ⟨73, 10⟩ s.R) supTailN5To9ECover.strips = true := by
  prawitz_kernel_rfl

private theorem support_five_to_nine_upper_row_4097
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn5 : 5 ≤ n) (hn9 : n ≤ 9)
    (hA : optimalConstant (n - 1) ≤ (4097 / 10000 : ℝ))
    (hC : (4097 / 10000 : ℝ) ≤ optimalConstant n)
    {H : ℝ}
    (hmax : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (7361 / 4000 : ℝ) 3) :
    normalizedScore P n < (4097 / 10000 : ℝ) := by
  have hn_mem : n ∈ supTailN5To9ACover.ns := by
    have hc : n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl <;> simp [supTailN5To9ACover]
  have hlo : supTailN5To9ACover.rhoStart.toReal = (7361 / 4000 : ℝ) := by
    change (URat.mk 7361 4000).toReal = (7361 / 4000 : ℝ); norm_num [URat.toReal]
  have hhi : supTailN5To9ACover.rhoEnd.toReal = (3 : ℝ) := by
    change (URat.mk 3 1).toReal = (3 : ℝ); norm_num [URat.toReal]
  have htgt : supTailN5To9ACover.target.toReal = (4097 / 10000 : ℝ) := by
    change (URat.mk 4097 10000).toReal = (4097 / 10000 : ℝ); norm_num [URat.toReal]
  have hρ' : thirdAbsoluteMoment P ∈
      Set.Icc supTailN5To9ACover.rhoStart.toReal supTailN5To9ACover.rhoEnd.toReal := by
    rwa [hlo, hhi]
  rw [← htgt]
  refine hP.normalizedScore_lt_of_checkSupportCoverSpec_stepR
    supTailN5To9ACover_ok supTailN5To9A_stepR_loc hn_mem hρ' ?_
  intro p hp hrp
  change p ∈ [(⟨2, 1⟩, ⟨41, 10⟩), (⟨9, 4⟩, ⟨9, 2⟩), (⟨5, 2⟩, ⟨49, 10⟩), (⟨3, 1⟩, ⟨57, 10⟩)] at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · refine ae_abs_le_of_support_lt fun y hy => ?_
    have hR : ((164 : Nat) : ℝ) / 40 = (⟨41, 10⟩ : URat).toReal := by norm_num [URat.toReal]
    rw [← hR]
    interval_cases n
    · exact checkDirectSupportRowMesh_sound_of_ge_4097 hP directSupportRowExtra_n5_9_2_1_n5_ok hA hC hmax hrp hy
    · exact checkDirectSupportRowMesh_sound_of_ge_4097 hP directSupportRowExtra_n5_9_2_1_n6_ok hA hC hmax hrp hy
    · exact checkDirectSupportRowMesh_sound_of_ge_4097 hP directSupportRowExtra_n5_9_2_1_n7_ok hA hC hmax hrp hy
    · exact checkDirectSupportRowMesh_sound_of_ge_4097 hP directSupportRowExtra_n5_9_2_1_n8_ok hA hC hmax hrp hy
    · exact checkDirectSupportRowMesh_sound_of_ge_4097 hP directSupportRowExtra_n5_9_2_1_n9_ok hA hC hmax hrp hy
  · refine ae_abs_le_of_support_lt fun y hy => ?_
    have hR : ((180 : Nat) : ℝ) / 40 = (⟨9, 2⟩ : URat).toReal := by norm_num [URat.toReal]
    rw [← hR]
    interval_cases n
    · exact checkDirectSupportRowMesh_sound_of_ge_4097 hP directSupportRowExtra_n5_9_9_4_n5_ok hA hC hmax hrp hy
    · exact checkDirectSupportRowMesh_sound_of_ge_4097 hP directSupportRowExtra_n5_9_9_4_n6_ok hA hC hmax hrp hy
    · exact checkDirectSupportRowMesh_sound_of_ge_4097 hP directSupportRowExtra_n5_9_9_4_n7_ok hA hC hmax hrp hy
    · exact checkDirectSupportRowMesh_sound_of_ge_4097 hP directSupportRowExtra_n5_9_9_4_n8_ok hA hC hmax hrp hy
    · exact checkDirectSupportRowMesh_sound_of_ge_4097 hP directSupportRowExtra_n5_9_9_4_n9_ok hA hC hmax hrp hy
  · refine ae_abs_le_of_support_lt fun y hy => ?_
    have hR : ((196 : Nat) : ℝ) / 40 = (⟨49, 10⟩ : URat).toReal := by norm_num [URat.toReal]
    rw [← hR]
    interval_cases n
    · exact checkDirectSupportRowMesh_sound_of_ge_4097 hP directSupportRowExtra_n5_9_5_2_n5_ok hA hC hmax hrp hy
    · exact checkDirectSupportRowMesh_sound_of_ge_4097 hP directSupportRowExtra_n5_9_5_2_n6_ok hA hC hmax hrp hy
    · exact checkDirectSupportRowMesh_sound_of_ge_4097 hP directSupportRowExtra_n5_9_5_2_n7_ok hA hC hmax hrp hy
    · exact checkDirectSupportRowMesh_sound_of_ge_4097 hP directSupportRowExtra_n5_9_5_2_n8_ok hA hC hmax hrp hy
    · exact checkDirectSupportRowMesh_sound_of_ge_4097 hP directSupportRowExtra_n5_9_5_2_n9_ok hA hC hmax hrp hy
  · refine ae_abs_le_of_support_lt fun y hy => ?_
    have hR : ((228 : Nat) : ℝ) / 40 = (⟨57, 10⟩ : URat).toReal := by norm_num [URat.toReal]
    rw [← hR]
    interval_cases n
    · exact checkDirectSupportRowMesh_sound_of_ge_4097 hP directSupportRowExtra_n5_9_3_1_n5_ok hA hC hmax hrp hy
    · exact checkDirectSupportRowMesh_sound_of_ge_4097 hP directSupportRowExtra_n5_9_3_1_n6_ok hA hC hmax hrp hy
    · exact checkDirectSupportRowMesh_sound_of_ge_4097 hP directSupportRowExtra_n5_9_3_1_n7_ok hA hC hmax hrp hy
    · exact checkDirectSupportRowMesh_sound_of_ge_4097 hP directSupportRowExtra_n5_9_3_1_n8_ok hA hC hmax hrp hy
    · exact checkDirectSupportRowMesh_sound_of_ge_4097 hP directSupportRowExtra_n5_9_3_1_n9_ok hA hC hmax hrp hy

/-- **Strict `4097 / 10000` `n = 5` optimizer localization (`j:finite:region-table` + `j:finite:supportrows` + `j:finite:gapfree5`):**
for any positive closed-CDF maximizing pair `(P, H)` at `n = 5` under
`optimalConstant 4 ≤ 4097 / 10000 ≤ optimalConstant 5`:
1. `thirdAbsoluteMoment P < 6 / 5`,
2. `optimalConstant 5 ≤ 501 / 1000`,
3. `(thirdAbsoluteMoment P ≤ 11 / 10 → ∀ᵐ x ∂P, |x| ≤ 11 / 5)` and similarly for `(23/20, 47/20)`,
   `(237/200, 49/20)`, and `∀ᵐ x ∂P, |x| ≤ 99 / 40`,
4. `¬ (477 / 400 ≤ thirdAbsoluteMoment P ∧ 17 / 50 ≤ signedSecondMoment P)`. -/
theorem n5_optimizer_localization_of_ge_4097
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hA : optimalConstant 4 ≤ (4097 / 10000 : ℝ))
    (hC : (4097 / 10000 : ℝ) ≤ optimalConstant 5)
    {H : ℝ}
    (hmax : Real.sqrt ((5 : ℕ) : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P 5 H - gaussianCDF (H / Real.sqrt ((5 : ℕ) : ℝ))) = optimalConstant 5) :
    thirdAbsoluteMoment P < (6 / 5 : ℝ) ∧
      optimalConstant 5 ≤ (501 / 1000 : ℝ) ∧
      (thirdAbsoluteMoment P ≤ (11 / 10 : ℝ) → ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ (11 / 5 : ℝ)) ∧
      (thirdAbsoluteMoment P ≤ (23 / 20 : ℝ) → ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ (47 / 20 : ℝ)) ∧
      (thirdAbsoluteMoment P ≤ (237 / 200 : ℝ) → ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ (49 / 20 : ℝ)) ∧
      (∀ᵐ x ∂(P : Measure ℝ), |x| ≤ (99 / 40 : ℝ)) ∧
      ¬ ((477 / 400 : ℝ) ≤ thirdAbsoluteMoment P ∧ (17 / 50 : ℝ) ≤ signedSecondMoment P) := by
  have hmax5 : Real.sqrt (5 : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P 5 H - gaussianCDF (H / Real.sqrt (5 : ℝ))) = optimalConstant 5 := by
    simpa using hmax
  have hρ_lt : thirdAbsoluteMoment P < (6 / 5 : ℝ) := by
    by_contra hge
    have hρ_lo : (6 / 5 : ℝ) ≤ thirdAbsoluteMoment P := not_lt.mp hge
    have hC_le : optimalConstant 5 ≤ normalizedScore P 5 :=
      optimalConstant_le_normalizedScore_of_rawRatio hP (by decide) hmax
    have hlt : normalizedScore P 5 < (4097 / 10000 : ℝ) := by
      rcases le_or_gt (thirdAbsoluteMoment P) (7361 / 4000 : ℝ) with h1 | h1
      · refine hP.normalizedScore_five_lt_fourier_cap_of_step_support ?_ ⟨hρ_lo, h1⟩
        intro p hp hrp
        change p ∈ [(⟨5, 4⟩, ⟨13, 5⟩), (⟨7, 5⟩, ⟨117, 40⟩), (⟨3, 2⟩, ⟨25, 8⟩),
          (⟨8, 5⟩, ⟨133, 40⟩), (⟨17, 10⟩, ⟨7, 2⟩), (⟨7361, 4000⟩, ⟨15, 4⟩)] at hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
        · refine ae_abs_le_of_support_lt fun y hy => ?_
          have hlt_y := checkDirectSupportRowMesh_sound_of_ge_4097 hP directSupportRow_n5_5_4_n5_ok hA hC hmax hrp hy
          have hR : ((104 : Nat) : ℝ) / 40 = (⟨13, 5⟩ : URat).toReal := by norm_num [URat.toReal]
          rwa [hR] at hlt_y
        · refine ae_abs_le_of_support_lt fun y hy => ?_
          have hlt_y := checkDirectSupportRowMesh_sound_of_ge_4097 hP directSupportRow_n5_7_5_n5_ok hA hC hmax hrp hy
          have hR : ((117 : Nat) : ℝ) / 40 = (⟨117, 40⟩ : URat).toReal := by norm_num [URat.toReal]
          rwa [hR] at hlt_y
        · refine ae_abs_le_of_support_lt fun y hy => ?_
          have hlt_y := checkDirectSupportRowMesh_sound_of_ge_4097 hP directSupportRow_n5_3_2_n5_ok hA hC hmax hrp hy
          have hR : ((125 : Nat) : ℝ) / 40 = (⟨25, 8⟩ : URat).toReal := by norm_num [URat.toReal]
          rwa [hR] at hlt_y
        · refine ae_abs_le_of_support_lt fun y hy => ?_
          have hlt_y := checkDirectSupportRowMesh_sound_of_ge_4097 hP directSupportRow_n5_8_5_n5_ok hA hC hmax hrp hy
          have hR : ((133 : Nat) : ℝ) / 40 = (⟨133, 40⟩ : URat).toReal := by norm_num [URat.toReal]
          rwa [hR] at hlt_y
        · refine ae_abs_le_of_support_lt fun y hy => ?_
          have hlt_y := checkDirectSupportRowMesh_sound_of_ge_4097 hP directSupportRow_n5_17_10_n5_ok hA hC hmax hrp hy
          have hR : ((140 : Nat) : ℝ) / 40 = (⟨7, 2⟩ : URat).toReal := by norm_num [URat.toReal]
          rwa [hR] at hlt_y
        · refine ae_abs_le_of_support_lt fun y hy => ?_
          have hlt_y := checkDirectSupportRowMesh_sound_of_ge_4097 hP directSupportRow_n5_7361_4000_n5_ok hA hC hmax hrp hy
          have hR : ((150 : Nat) : ℝ) / 40 = (⟨15, 4⟩ : URat).toReal := by norm_num [URat.toReal]
          rwa [hR] at hlt_y
      · rcases le_or_gt (thirdAbsoluteMoment P) (3 : ℝ) with h2 | h2
        · exact support_five_to_nine_upper_row_4097 hP (by decide) (by decide) hA hC hmax ⟨h1.le, h2⟩
        · have hcant : (5420 / 4097 : ℝ) * Real.sqrt ((5 : ℕ) : ℝ) < 3 :=
            cantelli_threshold_lt_of_sq (by norm_num) (by norm_num)
          exact hP.normalizedScore_lt_fourier_cap_of_cantelli (by decide) (hcant.trans h2)
    linarith
  have hs_11_10 : thirdAbsoluteMoment P ≤ (11 / 10 : ℝ) → ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ (11 / 5 : ℝ) := by
    intro hr
    have hr_u : thirdAbsoluteMoment P ≤ (⟨11, 10⟩ : URat).toReal := by unfold URat.toReal; push_cast; linarith
    refine ae_abs_le_of_support_lt fun y hy => ?_
    have hlt_y := checkDirectSupportRowMesh_sound_of_ge_4097 hP directSupportRow_n5_11_10_n5_ok hA hC hmax hr_u hy
    have hR : ((88 : Nat) : ℝ) / 40 = (11 / 5 : ℝ) := by norm_num
    rwa [hR] at hlt_y
  have hs_23_20 : thirdAbsoluteMoment P ≤ (23 / 20 : ℝ) → ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ (47 / 20 : ℝ) := by
    intro hr
    have hr_u : thirdAbsoluteMoment P ≤ (⟨23, 20⟩ : URat).toReal := by unfold URat.toReal; push_cast; linarith
    refine ae_abs_le_of_support_lt fun y hy => ?_
    have hlt_y := checkDirectSupportRowMesh_sound_of_ge_4097 hP directSupportRow_n5_23_20_n5_ok hA hC hmax hr_u hy
    have hR : ((94 : Nat) : ℝ) / 40 = (47 / 20 : ℝ) := by norm_num
    rwa [hR] at hlt_y
  have hs_237_200 : thirdAbsoluteMoment P ≤ (237 / 200 : ℝ) → ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ (49 / 20 : ℝ) := by
    intro hr
    have hr_u : thirdAbsoluteMoment P ≤ (⟨237, 200⟩ : URat).toReal := by unfold URat.toReal; push_cast; linarith
    refine ae_abs_le_of_support_lt fun y hy => ?_
    have hlt_y := checkDirectSupportRowMesh_sound_of_ge_4097 hP directSupportRow_n5_237_200_n5_ok hA hC hmax hr_u hy
    have hR : ((98 : Nat) : ℝ) / 40 = (49 / 20 : ℝ) := by norm_num
    rwa [hR] at hlt_y
  have hs_6_5 : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ (99 / 40 : ℝ) := by
    have hr_u : thirdAbsoluteMoment P ≤ (⟨6, 5⟩ : URat).toReal := by
      unfold URat.toReal; push_cast; linarith [hρ_lt]
    refine ae_abs_le_of_support_lt fun y hy => ?_
    have hlt_y := checkDirectSupportRowMesh_sound_of_ge_4097 hP directSupportRow_n5_6_5_n5_ok hA hC hmax hr_u hy
    have hR : ((99 : Nat) : ℝ) / 40 = (99 / 40 : ℝ) := by norm_num
    rwa [hR] at hlt_y
  have hno_corner : ¬ ((477 / 400 : ℝ) ≤ thirdAbsoluteMoment P ∧ (17 / 50 : ℝ) ≤ signedSecondMoment P) := by
    rintro ⟨hr_lo, hb_lo⟩
    have hb_hi : signedSecondMoment P ≤ (35139006743001 / 100000000000000 : ℝ) := by
      have hcap := hP.abs_signedSecondMoment_lt_of_rho_le hρ_lt.le
        (b := (35139006743001 / 100000000000000 : ℝ)) ⟨by norm_num, by norm_num⟩ (by norm_num)
      exact (le_abs_self _).trans hcap.le
    have hcorner := hP.rawScore_five_lt_fourier_cap_of_positive_corner ⟨hr_lo, hρ_lt.le⟩ ⟨hb_lo, hb_hi⟩ H
    linarith [hmax5, hC]
  exact ⟨hρ_lt, optimalConstant_le_501_div_1000_of_pred_le_4097 (by decide) hA,
    hs_11_10, hs_23_20, hs_237_200, hs_6_5, hno_corner⟩

/-- **Strict `4097 / 10000` `6 ≤ n ≤ 9` optimizer localization (`j:finite:region-table` + `j:finite:supportrows`):**
for any positive closed-CDF maximizing pair `(P, H)` at `6 ≤ n ≤ 9` under
`optimalConstant (n - 1) ≤ 4097 / 10000 ≤ optimalConstant n`:
1. `thirdAbsoluteMoment P < 237 / 200`,
2. `optimalConstant n ≤ 501 / 1000`,
3. `(thirdAbsoluteMoment P ≤ 11 / 10 → ∀ᵐ x ∂P, |x| ≤ 23 / 10)`,
   `(thirdAbsoluteMoment P ≤ 23 / 20 → ∀ᵐ x ∂P, |x| ≤ 12 / 5)`, and
   `∀ᵐ x ∂P, |x| ≤ 5 / 2`. -/
theorem n6_to_9_optimizer_localization_of_ge_4097
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn6 : 6 ≤ n) (hn9 : n ≤ 9)
    (hA : optimalConstant (n - 1) ≤ (4097 / 10000 : ℝ))
    (hC : (4097 / 10000 : ℝ) ≤ optimalConstant n)
    {H : ℝ}
    (hmax : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n) :
    thirdAbsoluteMoment P < (237 / 200 : ℝ) ∧
      optimalConstant n ≤ (501 / 1000 : ℝ) ∧
      (thirdAbsoluteMoment P ≤ (11 / 10 : ℝ) → ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ (23 / 10 : ℝ)) ∧
      (thirdAbsoluteMoment P ≤ (23 / 20 : ℝ) → ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ (12 / 5 : ℝ)) ∧
      (∀ᵐ x ∂(P : Measure ℝ), |x| ≤ (5 / 2 : ℝ)) := by
  have hρ_lt : thirdAbsoluteMoment P < (237 / 200 : ℝ) := by
    by_contra hge
    have hρ_lo : (237 / 200 : ℝ) ≤ thirdAbsoluteMoment P := not_lt.mp hge
    have hC_le : optimalConstant n ≤ normalizedScore P n :=
      optimalConstant_le_normalizedScore_of_rawRatio hP (by omega) hmax
    have hlt : normalizedScore P n < (4097 / 10000 : ℝ) := by
      rcases le_or_gt (thirdAbsoluteMoment P) (7361 / 4000 : ℝ) with h1 | h1
      · refine hP.normalizedScore_six_to_nine_lt_fourier_cap_of_step_support ⟨hn6, hn9⟩ ?_ ⟨hρ_lo, h1⟩
        intro p hp hrp
        change p ∈ [(⟨6, 5⟩, ⟨13, 5⟩), (⟨7, 5⟩, ⟨3, 1⟩), (⟨3, 2⟩, ⟨16, 5⟩),
          (⟨8, 5⟩, ⟨17, 5⟩), (⟨17, 10⟩, ⟨18, 5⟩), (⟨7361, 4000⟩, ⟨19, 5⟩)] at hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
        · refine ae_abs_le_of_support_lt fun y hy => ?_
          have hR : ((104 : Nat) : ℝ) / 40 = (⟨13, 5⟩ : URat).toReal := by norm_num [URat.toReal]
          rw [← hR]
          interval_cases n
          · exact checkDirectSupportRowMesh_sound_of_ge_4097 hP directSupportRow_n6_9_6_5_n6_ok hA hC hmax hrp hy
          · exact checkDirectSupportRowMesh_sound_of_ge_4097 hP directSupportRow_n6_9_6_5_n7_ok hA hC hmax hrp hy
          · exact checkDirectSupportRowMesh_sound_of_ge_4097 hP directSupportRow_n6_9_6_5_n8_ok hA hC hmax hrp hy
          · exact checkDirectSupportRowMesh_sound_of_ge_4097 hP directSupportRow_n6_9_6_5_n9_ok hA hC hmax hrp hy
        · refine ae_abs_le_of_support_lt fun y hy => ?_
          have hR : ((120 : Nat) : ℝ) / 40 = (⟨3, 1⟩ : URat).toReal := by norm_num [URat.toReal]
          rw [← hR]
          interval_cases n
          · exact checkDirectSupportRowMesh_sound_of_ge_4097 hP directSupportRow_n6_9_7_5_n6_ok hA hC hmax hrp hy
          · exact checkDirectSupportRowMesh_sound_of_ge_4097 hP directSupportRow_n6_9_7_5_n7_ok hA hC hmax hrp hy
          · exact checkDirectSupportRowMesh_sound_of_ge_4097 hP directSupportRow_n6_9_7_5_n8_ok hA hC hmax hrp hy
          · exact checkDirectSupportRowMesh_sound_of_ge_4097 hP directSupportRow_n6_9_7_5_n9_ok hA hC hmax hrp hy
        · refine ae_abs_le_of_support_lt fun y hy => ?_
          have hR : ((128 : Nat) : ℝ) / 40 = (⟨16, 5⟩ : URat).toReal := by norm_num [URat.toReal]
          rw [← hR]
          interval_cases n
          · exact checkDirectSupportRowMesh_sound_of_ge_4097 hP directSupportRow_n6_9_3_2_n6_ok hA hC hmax hrp hy
          · exact checkDirectSupportRowMesh_sound_of_ge_4097 hP directSupportRow_n6_9_3_2_n7_ok hA hC hmax hrp hy
          · exact checkDirectSupportRowMesh_sound_of_ge_4097 hP directSupportRow_n6_9_3_2_n8_ok hA hC hmax hrp hy
          · exact checkDirectSupportRowMesh_sound_of_ge_4097 hP directSupportRow_n6_9_3_2_n9_ok hA hC hmax hrp hy
        · refine ae_abs_le_of_support_lt fun y hy => ?_
          have hR : ((136 : Nat) : ℝ) / 40 = (⟨17, 5⟩ : URat).toReal := by norm_num [URat.toReal]
          rw [← hR]
          interval_cases n
          · exact checkDirectSupportRowMesh_sound_of_ge_4097 hP directSupportRow_n6_9_8_5_n6_ok hA hC hmax hrp hy
          · exact checkDirectSupportRowMesh_sound_of_ge_4097 hP directSupportRow_n6_9_8_5_n7_ok hA hC hmax hrp hy
          · exact checkDirectSupportRowMesh_sound_of_ge_4097 hP directSupportRow_n6_9_8_5_n8_ok hA hC hmax hrp hy
          · exact checkDirectSupportRowMesh_sound_of_ge_4097 hP directSupportRow_n6_9_8_5_n9_ok hA hC hmax hrp hy
        · refine ae_abs_le_of_support_lt fun y hy => ?_
          have hR : ((144 : Nat) : ℝ) / 40 = (⟨18, 5⟩ : URat).toReal := by norm_num [URat.toReal]
          rw [← hR]
          interval_cases n
          · exact checkDirectSupportRowMesh_sound_of_ge_4097 hP directSupportRow_n6_9_17_10_n6_ok hA hC hmax hrp hy
          · exact checkDirectSupportRowMesh_sound_of_ge_4097 hP directSupportRow_n6_9_17_10_n7_ok hA hC hmax hrp hy
          · exact checkDirectSupportRowMesh_sound_of_ge_4097 hP directSupportRow_n6_9_17_10_n8_ok hA hC hmax hrp hy
          · exact checkDirectSupportRowMesh_sound_of_ge_4097 hP directSupportRow_n6_9_17_10_n9_ok hA hC hmax hrp hy
        · refine ae_abs_le_of_support_lt fun y hy => ?_
          have hR : ((152 : Nat) : ℝ) / 40 = (⟨19, 5⟩ : URat).toReal := by norm_num [URat.toReal]
          rw [← hR]
          interval_cases n
          · exact checkDirectSupportRowMesh_sound_of_ge_4097 hP directSupportRow_n6_9_7361_4000_n6_ok hA hC hmax hrp hy
          · exact checkDirectSupportRowMesh_sound_of_ge_4097 hP directSupportRow_n6_9_7361_4000_n7_ok hA hC hmax hrp hy
          · exact checkDirectSupportRowMesh_sound_of_ge_4097 hP directSupportRow_n6_9_7361_4000_n8_ok hA hC hmax hrp hy
          · exact checkDirectSupportRowMesh_sound_of_ge_4097 hP directSupportRow_n6_9_7361_4000_n9_ok hA hC hmax hrp hy
      · rcases le_or_gt (thirdAbsoluteMoment P) (3 : ℝ) with h2 | h2
        · exact support_five_to_nine_upper_row_4097 hP (by omega) hn9 hA hC hmax ⟨h1.le, h2⟩
        · rcases le_or_gt (thirdAbsoluteMoment P) (33 / 10 : ℝ) with h3 | h3
          · have hn_mem : n ∈ supTailN5To9BCover.ns := by
              have hc : n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 := by omega
              rcases hc with rfl | rfl | rfl | rfl <;> simp [supTailN5To9BCover]
            have hlo : supTailN5To9BCover.rhoStart.toReal = (3 : ℝ) := by
              change (URat.mk 3 1).toReal = (3 : ℝ); norm_num [URat.toReal]
            have hhi : supTailN5To9BCover.rhoEnd.toReal = (33 / 10 : ℝ) := by
              change (URat.mk 33 10).toReal = (33 / 10 : ℝ); norm_num [URat.toReal]
            have htgt : supTailN5To9BCover.target.toReal = (4097 / 10000 : ℝ) := by
              change (URat.mk 4097 10000).toReal = (4097 / 10000 : ℝ); norm_num [URat.toReal]
            have h3_u : thirdAbsoluteMoment P ≤ (⟨33, 10⟩ : URat).toReal := by
              unfold URat.toReal; push_cast; linarith
            have hae : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ (⟨31, 5⟩ : URat).toReal := by
              refine ae_abs_le_of_support_lt fun y hy => ?_
              have hR : ((248 : Nat) : ℝ) / 40 = (⟨31, 5⟩ : URat).toReal := by norm_num [URat.toReal]
              rw [← hR]
              interval_cases n
              · exact checkDirectSupportRowMesh_sound_of_ge_4097 hP directSupportRowExtra_n6_9_33_10_n6_ok hA hC hmax h3_u hy
              · exact checkDirectSupportRowMesh_sound_of_ge_4097 hP directSupportRowExtra_n6_9_33_10_n7_ok hA hC hmax h3_u hy
              · exact checkDirectSupportRowMesh_sound_of_ge_4097 hP directSupportRowExtra_n6_9_33_10_n8_ok hA hC hmax h3_u hy
              · exact checkDirectSupportRowMesh_sound_of_ge_4097 hP directSupportRowExtra_n6_9_33_10_n9_ok hA hC hmax h3_u hy
            have hρ' : thirdAbsoluteMoment P ∈
                Set.Icc supTailN5To9BCover.rhoStart.toReal supTailN5To9BCover.rhoEnd.toReal := by
              rw [hlo, hhi]; exact ⟨h2.le, h3⟩
            rw [← htgt]
            exact hP.normalizedScore_lt_of_checkSupportCoverSpec_constR
              supTailN5To9BCover_ok supTailN5To9B_constR_loc (by decide) hn_mem hae hρ'
          · by_cases hn_eq6 : n = 6
            · subst hn_eq6
              have hcant : (5420 / 4097 : ℝ) * Real.sqrt ((6 : ℕ) : ℝ) < 33 / 10 :=
                cantelli_threshold_lt_of_sq (by norm_num) (by norm_num)
              exact hP.normalizedScore_lt_fourier_cap_of_cantelli (by decide) (hcant.trans h3)
            · have hn7 : 7 ≤ n := by omega
              rcases le_or_gt (thirdAbsoluteMoment P) (71 / 20 : ℝ) with h4 | h4
              · have hn_mem : n ∈ supTailN5To9CCover.ns := by
                  have hc : n = 7 ∨ n = 8 ∨ n = 9 := by omega
                  rcases hc with rfl | rfl | rfl <;> simp [supTailN5To9CCover]
                have hlo : supTailN5To9CCover.rhoStart.toReal = (33 / 10 : ℝ) := by
                  change (URat.mk 33 10).toReal = (33 / 10 : ℝ); norm_num [URat.toReal]
                have hhi : supTailN5To9CCover.rhoEnd.toReal = (71 / 20 : ℝ) := by
                  change (URat.mk 71 20).toReal = (71 / 20 : ℝ); norm_num [URat.toReal]
                have htgt : supTailN5To9CCover.target.toReal = (4097 / 10000 : ℝ) := by
                  change (URat.mk 4097 10000).toReal = (4097 / 10000 : ℝ); norm_num [URat.toReal]
                have h4_u : thirdAbsoluteMoment P ≤ (⟨71, 20⟩ : URat).toReal := by
                  unfold URat.toReal; push_cast; linarith
                have hae : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ (⟨33, 5⟩ : URat).toReal := by
                  refine ae_abs_le_of_support_lt fun y hy => ?_
                  have hR : ((264 : Nat) : ℝ) / 40 = (⟨33, 5⟩ : URat).toReal := by norm_num [URat.toReal]
                  rw [← hR]
                  interval_cases n
                  · exact checkDirectSupportRowMesh_sound_of_ge_4097 hP directSupportRowExtra_n7_9_71_20_n7_ok hA hC hmax h4_u hy
                  · exact checkDirectSupportRowMesh_sound_of_ge_4097 hP directSupportRowExtra_n7_9_71_20_n8_ok hA hC hmax h4_u hy
                  · exact checkDirectSupportRowMesh_sound_of_ge_4097 hP directSupportRowExtra_n7_9_71_20_n9_ok hA hC hmax h4_u hy
                have hρ' : thirdAbsoluteMoment P ∈
                    Set.Icc supTailN5To9CCover.rhoStart.toReal supTailN5To9CCover.rhoEnd.toReal := by
                  rw [hlo, hhi]; exact ⟨h3.le, h4⟩
                rw [← htgt]
                exact hP.normalizedScore_lt_of_checkSupportCoverSpec_constR
                  supTailN5To9CCover_ok supTailN5To9C_constR_loc (by decide) hn_mem hae hρ'
              · by_cases hn_eq7 : n = 7
                · subst hn_eq7
                  have hcant : (5420 / 4097 : ℝ) * Real.sqrt ((7 : ℕ) : ℝ) < 71 / 20 :=
                    cantelli_threshold_lt_of_sq (by norm_num) (by norm_num)
                  exact hP.normalizedScore_lt_fourier_cap_of_cantelli (by decide) (hcant.trans h4)
                · have hn8 : 8 ≤ n := by omega
                  rcases le_or_gt (thirdAbsoluteMoment P) (19 / 5 : ℝ) with h5 | h5
                  · have hn_mem : n ∈ supTailN5To9DCover.ns := by
                      have hc : n = 8 ∨ n = 9 := by omega
                      rcases hc with rfl | rfl <;> simp [supTailN5To9DCover]
                    have hlo : supTailN5To9DCover.rhoStart.toReal = (71 / 20 : ℝ) := by
                      change (URat.mk 71 20).toReal = (71 / 20 : ℝ); norm_num [URat.toReal]
                    have hhi : supTailN5To9DCover.rhoEnd.toReal = (19 / 5 : ℝ) := by
                      change (URat.mk 19 5).toReal = (19 / 5 : ℝ); norm_num [URat.toReal]
                    have htgt : supTailN5To9DCover.target.toReal = (4097 / 10000 : ℝ) := by
                      change (URat.mk 4097 10000).toReal = (4097 / 10000 : ℝ); norm_num [URat.toReal]
                    have h5_u : thirdAbsoluteMoment P ≤ (⟨19, 5⟩ : URat).toReal := by
                      unfold URat.toReal; push_cast; linarith
                    have hae : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ (⟨7, 1⟩ : URat).toReal := by
                      refine ae_abs_le_of_support_lt fun y hy => ?_
                      have hR : ((280 : Nat) : ℝ) / 40 = (⟨7, 1⟩ : URat).toReal := by norm_num [URat.toReal]
                      rw [← hR]
                      interval_cases n
                      · exact checkDirectSupportRowMesh_sound_of_ge_4097 hP directSupportRowExtra_n8_9_19_5_n8_ok hA hC hmax h5_u hy
                      · exact checkDirectSupportRowMesh_sound_of_ge_4097 hP directSupportRowExtra_n8_9_19_5_n9_ok hA hC hmax h5_u hy
                    have hρ' : thirdAbsoluteMoment P ∈
                        Set.Icc supTailN5To9DCover.rhoStart.toReal supTailN5To9DCover.rhoEnd.toReal := by
                      rw [hlo, hhi]; exact ⟨h4.le, h5⟩
                    rw [← htgt]
                    exact hP.normalizedScore_lt_of_checkSupportCoverSpec_constR
                      supTailN5To9DCover_ok supTailN5To9D_constR_loc (by decide) hn_mem hae hρ'
                  · by_cases hn_eq8 : n = 8
                    · subst hn_eq8
                      have hcant : (5420 / 4097 : ℝ) * Real.sqrt ((8 : ℕ) : ℝ) < 19 / 5 :=
                        cantelli_threshold_lt_of_sq (by norm_num) (by norm_num)
                      exact hP.normalizedScore_lt_fourier_cap_of_cantelli (by decide) (hcant.trans h5)
                    · have hn_eq9 : n = 9 := by omega
                      subst hn_eq9
                      rcases le_or_gt (thirdAbsoluteMoment P) (4 : ℝ) with h6 | h6
                      · have hn_mem : (9 : ℕ) ∈ supTailN5To9ECover.ns := List.Mem.head []
                        have hlo : supTailN5To9ECover.rhoStart.toReal = (19 / 5 : ℝ) := by
                          change (URat.mk 19 5).toReal = (19 / 5 : ℝ); norm_num [URat.toReal]
                        have hhi : supTailN5To9ECover.rhoEnd.toReal = (4 : ℝ) := by
                          change (URat.mk 4 1).toReal = (4 : ℝ); norm_num [URat.toReal]
                        have htgt : supTailN5To9ECover.target.toReal = (4097 / 10000 : ℝ) := by
                          change (URat.mk 4097 10000).toReal = (4097 / 10000 : ℝ); norm_num [URat.toReal]
                        have h6_u : thirdAbsoluteMoment P ≤ (⟨4, 1⟩ : URat).toReal := by
                          unfold URat.toReal; push_cast; linarith
                        have hae : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ (⟨73, 10⟩ : URat).toReal := by
                          refine ae_abs_le_of_support_lt fun y hy => ?_
                          have hR : ((292 : Nat) : ℝ) / 40 = (⟨73, 10⟩ : URat).toReal := by norm_num [URat.toReal]
                          rw [← hR]
                          exact checkDirectSupportRowMesh_sound_of_ge_4097 hP directSupportRowExtra_n9_4_1_n9_ok hA hC hmax h6_u hy
                        have hρ' : thirdAbsoluteMoment P ∈
                            Set.Icc supTailN5To9ECover.rhoStart.toReal supTailN5To9ECover.rhoEnd.toReal := by
                          rw [hlo, hhi]; exact ⟨h5.le, h6⟩
                        rw [← htgt]
                        exact hP.normalizedScore_lt_of_checkSupportCoverSpec_constR
                          supTailN5To9ECover_ok supTailN5To9E_constR_loc (by decide) hn_mem hae hρ'
                      · have hcant : (5420 / 4097 : ℝ) * Real.sqrt ((9 : ℕ) : ℝ) < 4 :=
                          cantelli_threshold_lt_of_sq (by norm_num) (by norm_num)
                        exact hP.normalizedScore_lt_fourier_cap_of_cantelli (by decide) (hcant.trans h6)
    linarith
  have hs_11_10 : thirdAbsoluteMoment P ≤ (11 / 10 : ℝ) → ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ (23 / 10 : ℝ) := by
    intro hr
    have hr_u : thirdAbsoluteMoment P ≤ (⟨11, 10⟩ : URat).toReal := by unfold URat.toReal; push_cast; linarith
    refine ae_abs_le_of_support_lt fun y hy => ?_
    have hR : ((92 : Nat) : ℝ) / 40 = (23 / 10 : ℝ) := by norm_num
    rw [← hR]
    interval_cases n
    · exact checkDirectSupportRowMesh_sound_of_ge_4097 hP directSupportRow_n6_14_11_10_n6_ok hA hC hmax hr_u hy
    · exact checkDirectSupportRowMesh_sound_of_ge_4097 hP directSupportRow_n6_14_11_10_n7_ok hA hC hmax hr_u hy
    · exact checkDirectSupportRowMesh_sound_of_ge_4097 hP directSupportRow_n6_14_11_10_n8_ok hA hC hmax hr_u hy
    · exact checkDirectSupportRowMesh_sound_of_ge_4097 hP directSupportRow_n6_14_11_10_n9_ok hA hC hmax hr_u hy
  have hs_23_20 : thirdAbsoluteMoment P ≤ (23 / 20 : ℝ) → ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ (12 / 5 : ℝ) := by
    intro hr
    have hr_u : thirdAbsoluteMoment P ≤ (⟨23, 20⟩ : URat).toReal := by unfold URat.toReal; push_cast; linarith
    refine ae_abs_le_of_support_lt fun y hy => ?_
    have hR : ((96 : Nat) : ℝ) / 40 = (12 / 5 : ℝ) := by norm_num
    rw [← hR]
    interval_cases n
    · exact checkDirectSupportRowMesh_sound_of_ge_4097 hP directSupportRow_n6_14_23_20_n6_ok hA hC hmax hr_u hy
    · exact checkDirectSupportRowMesh_sound_of_ge_4097 hP directSupportRow_n6_14_23_20_n7_ok hA hC hmax hr_u hy
    · exact checkDirectSupportRowMesh_sound_of_ge_4097 hP directSupportRow_n6_14_23_20_n8_ok hA hC hmax hr_u hy
    · exact checkDirectSupportRowMesh_sound_of_ge_4097 hP directSupportRow_n6_14_23_20_n9_ok hA hC hmax hr_u hy
  have hs_237_200 : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ (5 / 2 : ℝ) := by
    have hr_u : thirdAbsoluteMoment P ≤ (⟨237, 200⟩ : URat).toReal := by
      unfold URat.toReal; push_cast; linarith [hρ_lt]
    refine ae_abs_le_of_support_lt fun y hy => ?_
    have hR : ((100 : Nat) : ℝ) / 40 = (5 / 2 : ℝ) := by norm_num
    rw [← hR]
    interval_cases n
    · exact checkDirectSupportRowMesh_sound_of_ge_4097 hP directSupportRow_n6_9_237_200_n6_ok hA hC hmax hr_u hy
    · exact checkDirectSupportRowMesh_sound_of_ge_4097 hP directSupportRow_n6_9_237_200_n7_ok hA hC hmax hr_u hy
    · exact checkDirectSupportRowMesh_sound_of_ge_4097 hP directSupportRow_n6_9_237_200_n8_ok hA hC hmax hr_u hy
    · exact checkDirectSupportRowMesh_sound_of_ge_4097 hP directSupportRow_n6_9_237_200_n9_ok hA hC hmax hr_u hy
  exact ⟨hρ_lt, optimalConstant_le_501_div_1000_of_pred_le_4097 (by omega) hA,
    hs_11_10, hs_23_20, hs_237_200⟩

/-! ## 3. Universal Sign-Mass and Conditional-Variance Root Box (`ρ ≤ r_cap ≤ 6 / 5`) -/

/-- Universal root-box enclosure for any `StandardizedLaw P` (retaining arbitrary zero atoms
`P {0} ≥ 0`) with `thirdAbsoluteMoment P ≤ r_cap` and `r_cap ≤ 6 / 5`:
- `(P (Ioi 0) : ℝ) ∈ [11261 / (25000 * r_cap^2), 1 - 11261 / (25000 * r_cap^2)]`,
- `(∫ x^2 ∂Mixture.negativeSignNoise P) ∈ [0, 1 / 2]`, and
- `(∫ x^2 ∂Mixture.positiveSignNoise P) ∈ [0, 1 / 2]`. -/
theorem StandardizedLaw.signMass_and_noiseVariance_root_bounds
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {r_cap : ℝ} (hr_pos : 0 < r_cap) (hr : thirdAbsoluteMoment P ≤ r_cap)
    (hr_le : r_cap ≤ (6 / 5 : ℝ)) :
    (P (Ioi (0 : ℝ)) : ℝ) ∈
        Icc ((11261 / 25000 : ℝ) / r_cap ^ 2) (1 - (11261 / 25000 : ℝ) / r_cap ^ 2) ∧
      (∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P) ∈ Icc (0 : ℝ) (1 / 2) ∧
      (∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P) ∈ Icc (0 : ℝ) (1 / 2) := by
  set p : ℝ := (P (Ioi (0 : ℝ)) : ℝ)
  set q : ℝ := 1 - p
  obtain ⟨hp_pos, hq_pos_c, hpq_add⟩ := hP.signMass_pos_and_add_one
  have hqc : (P (Ioi (0 : ℝ))ᶜ : ℝ) = q := by dsimp [q, p]; linarith
  have hq_pos : 0 < q := by rwa [← hqc]
  have hp_coe : p = (P : Measure ℝ).real (Ioi (0 : ℝ)) := by
    simp [p, measureReal_def, ← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
  -- 1. `signMassConst > 11261 / 25000`:
  have hsmc_gt : (11261 / 25000 : ℝ) ≤ signMassConst := by
    unfold signMassConst
    linarith [sqrt7_bounds.1]
  have hr2 : thirdAbsoluteMoment P ^ 2 ≤ r_cap ^ 2 :=
    pow_le_pow_left₀ hP.thirdAbsoluteMoment_pos.le hr 2
  have hp_lo : (11261 / 25000 : ℝ) / r_cap ^ 2 ≤ p := by
    rw [div_le_iff₀ (sq_pos_of_pos hr_pos)]
    have h1 := hP.signMassConst_le_rho_sq_mul_pos_prob
    rw [← hp_coe] at h1
    have h2 : thirdAbsoluteMoment P ^ 2 * p ≤ r_cap ^ 2 * p :=
      mul_le_mul_of_nonneg_right hr2 hp_pos.le
    linarith
  have hp_hi : p ≤ 1 - (11261 / 25000 : ℝ) / r_cap ^ 2 := by
    have href := (hP.reflected).signMassConst_le_rho_sq_mul_pos_prob
    rw [thirdAbsoluteMoment_reflectedLaw] at href
    have hneg_le_q : (reflectedLaw P : Measure ℝ).real (Ioi 0) ≤ q := by
      have href_eq : (reflectedLaw P : Measure ℝ).real (Ioi 0) = (P : Measure ℝ).real (Iio 0) := by
        rw [reflectedLaw_coe, map_measureReal_apply (by fun_prop) measurableSet_Ioi]
        have hpre : (fun x : ℝ => -x) ⁻¹' Ioi (0 : ℝ) = Iio (0 : ℝ) := by ext x; simp
        rw [hpre]
      rw [href_eq, ← hqc]
      have hqc_real : (P (Ioi (0 : ℝ))ᶜ : ℝ) = (P : Measure ℝ).real (Ioi (0 : ℝ))ᶜ := by
        simp [measureReal_def, ← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
      rw [hqc_real]
      exact measureReal_mono (fun x (hx : x < 0) => not_lt.mpr hx.le)
    have hq_lo : (11261 / 25000 : ℝ) / r_cap ^ 2 ≤ q := by
      rw [div_le_iff₀ (sq_pos_of_pos hr_pos)]
      have h2 : thirdAbsoluteMoment P ^ 2 * (reflectedLaw P : Measure ℝ).real (Ioi 0) ≤ r_cap ^ 2 * q := by
        calc
          thirdAbsoluteMoment P ^ 2 * (reflectedLaw P : Measure ℝ).real (Ioi 0)
            ≤ thirdAbsoluteMoment P ^ 2 * q :=
              mul_le_mul_of_nonneg_left hneg_le_q (sq_nonneg _)
          _ ≤ r_cap ^ 2 * q := mul_le_mul_of_nonneg_right hr2 hq_pos.le
      linarith
    dsimp [q] at hq_lo
    linarith
  -- 2. `s₀, s₁ ≤ 11 / 25 ≤ 1 / 2` via `m ≥ 1 / (2 ρ)` and `h = p q / m`:
  set s₀ : ℝ := ∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P
  set s₁ : ℝ := ∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P
  have hs₀_nn : 0 ≤ s₀ := integral_nonneg fun _ => sq_nonneg _
  have hs₁_nn : 0 ≤ s₁ := integral_nonneg fun _ => sq_nonneg _
  have hm_ge : 1 / (2 * r_cap) ≤ halfAbsMean P := by
    have hm0 := hP.halfAbsMean_ge_of_beta_rho
    have h1 : 1 / (2 * r_cap) ≤ (1 + signedSecondMoment P ^ 2) / (2 * thirdAbsoluteMoment P) := by
      exact div_le_div₀ (by positivity) (by nlinarith [sq_nonneg (signedSecondMoment P)])
        (by positivity [hP.thirdAbsoluteMoment_pos]) (by linarith)
    exact h1.trans hm0
  have hh_eq := (halfAbsMean_eq_pq_div_signScaleH hP).2
  have hh_le : signScaleH P ≤ 2 * r_cap * (p * q) := by
    rw [hh_eq, div_le_iff₀ hP.halfAbsMean_pos]
    have hmul := mul_le_mul_of_nonneg_left hm_ge (mul_nonneg hp_pos.le hq_pos.le)
    have hsimp : p * q * (1 / (2 * r_cap)) = (p * q) / (2 * r_cap) := by ring
    rw [hsimp] at hmul
    have hr_ne : (2 * r_cap) ≠ 0 := by positivity
    have := (div_le_iff₀ (by positivity : 0 < 2 * r_cap)).mp hmul
    linarith
  have hh2_eq : p * q + (q * s₀ + p * s₁) = (signScaleH P) ^ 2 := by
    rw [signScaleH_sq_eq hP]
    unfold Mixture.signTotalVariance Mixture.signNoiseBudget
    rw [hqc]
  have hh2_le : (signScaleH P) ^ 2 ≤ 4 * r_cap ^ 2 * (p * q) ^ 2 := by
    have := pow_le_pow_left₀ (signScaleH_pos hP).le hh_le 2
    linarith [show (2 * r_cap * (p * q)) ^ 2 = 4 * r_cap ^ 2 * (p * q) ^ 2 by ring]
  have hpq_le : p * q ≤ (1 / 4 : ℝ) := by
    have : 0 ≤ (p - 1 / 2) ^ 2 := sq_nonneg _
    dsimp [q]; nlinarith
  have hp_le1 : p ≤ 1 := by dsimp [q] at hq_pos; linarith
  have hq_le1 : q ≤ 1 := by linarith
  have hrcap2 : r_cap ^ 2 ≤ (36 / 25 : ℝ) := by nlinarith
  have h4rv_le : 4 * r_cap ^ 2 * (p * q) - 1 ≤ (11 / 25 : ℝ) := by
    have : 4 * r_cap ^ 2 * (p * q) ≤ 4 * (36 / 25 : ℝ) * (1 / 4) := by
      nlinarith [mul_nonneg hp_pos.le hq_pos.le]
    linarith
  have hs0_le : s₀ ≤ (1 / 2 : ℝ) := by
    have hqs0 : q * s₀ ≤ q * (p * (4 * r_cap ^ 2 * (p * q) - 1)) := by
      have : q * s₀ + p * s₁ ≤ p * q * (4 * r_cap ^ 2 * (p * q) - 1) := by linarith
      have : q * s₀ ≤ p * q * (4 * r_cap ^ 2 * (p * q) - 1) := by
        linarith [mul_nonneg hp_pos.le hs₁_nn]
      linarith [show p * q * (4 * r_cap ^ 2 * (p * q) - 1) = q * (p * (4 * r_cap ^ 2 * (p * q) - 1)) by ring]
    have hs0_1 : s₀ ≤ p * (4 * r_cap ^ 2 * (p * q) - 1) := le_of_mul_le_mul_left hqs0 hq_pos
    rcases le_or_gt (4 * r_cap ^ 2 * (p * q) - 1) 0 with hneg | hpos
    · have : p * (4 * r_cap ^ 2 * (p * q) - 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hp_pos.le hneg
      linarith
    · have : p * (4 * r_cap ^ 2 * (p * q) - 1) ≤ 1 * (11 / 25 : ℝ) :=
        mul_le_mul hp_le1 h4rv_le hpos.le zero_le_one
      linarith
  have hs1_le : s₁ ≤ (1 / 2 : ℝ) := by
    have hps1 : p * s₁ ≤ p * (q * (4 * r_cap ^ 2 * (p * q) - 1)) := by
      have : q * s₀ + p * s₁ ≤ p * q * (4 * r_cap ^ 2 * (p * q) - 1) := by linarith
      have : p * s₁ ≤ p * q * (4 * r_cap ^ 2 * (p * q) - 1) := by
        linarith [mul_nonneg hq_pos.le hs₀_nn]
      linarith [show p * q * (4 * r_cap ^ 2 * (p * q) - 1) = p * (q * (4 * r_cap ^ 2 * (p * q) - 1)) by ring]
    have hs1_1 : s₁ ≤ q * (4 * r_cap ^ 2 * (p * q) - 1) := le_of_mul_le_mul_left hps1 hp_pos
    rcases le_or_gt (4 * r_cap ^ 2 * (p * q) - 1) 0 with hneg | hpos
    · have : q * (4 * r_cap ^ 2 * (p * q) - 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hq_pos.le hneg
      linarith
    · have : q * (4 * r_cap ^ 2 * (p * q) - 1) ≤ 1 * (11 / 25 : ℝ) :=
        mul_le_mul hq_le1 h4rv_le hpos.le zero_le_one
      linarith
  exact ⟨⟨hp_lo, hp_hi⟩, ⟨hs₀_nn, hs0_le⟩, ⟨hs₁_nn, hs1_le⟩⟩

/-! ## 4. Actual Support-Gap Defect to Inward-Width Bridge (`exists_inward_bounds_with_supportGapDefect`) -/

/-- **Unconditional inward-width & physical-defect bridge for EVERY `StandardizedLaw P`:**
without any atomlessness, central-gap, or bounded-support assumption, there exist inward widths
`a₀ ∈ [0, p]` and `a₁ ∈ [0, 1 - p]` (`p = (P (Ioi 0) : ℝ)`) such that:
1. `U₀ ≤ a₀` a.e. under `Mixture.negativeSignNoise P` and `-a₁ ≤ U₁` a.e. under
   `Mixture.positiveSignNoise P`,
2. for every `σ ≤ √10`, `physical_defect_halfplane` holds with `D = supportGapDefect P`, and
3. for every `σ ∈ [1, √10]`, `physical_defect_sharp_scalar` holds with `D = supportGapDefect P`. -/
theorem StandardizedLaw.exists_inward_bounds_with_supportGapDefect
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P) :
    let p := (P (Ioi (0 : ℝ)) : ℝ)
    let q := 1 - p
    let v := p * q
    let h := signScaleH P
    let s₀ := ∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P
    let s₁ := ∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P
    let μ₀ := ∫ x : ℝ, x ^ 3 ∂Mixture.negativeSignNoise P
    let μ₁ := ∫ x : ℝ, x ^ 3 ∂Mixture.positiveSignNoise P
    ∃ a₀ ∈ Icc (0 : ℝ) p, ∃ a₁ ∈ Icc (0 : ℝ) q,
      (∀ᵐ u ∂Mixture.negativeSignNoise P, u ≤ a₀) ∧
      (∀ᵐ u ∂Mixture.positiveSignNoise P, -a₁ ≤ u) ∧
      (∀ {σ : ℝ}, σ ≤ Real.sqrt 10 →
        bernoulliDefectSq σ p + 6 * v * inwardConcaveF a₀ a₁ +
          q * s₀ * (3 * p * (σ + 3) - 6 * a₀) +
          p * s₁ * (3 * q * (σ + 1) - 6 * a₁) -
          (σ + 1) * q * μ₀ + (σ - 1) * p * μ₁ ≤
            supportGapDefect P * h ^ 3) ∧
      (∀ {σ : ℝ}, 1 ≤ σ → σ ≤ Real.sqrt 10 →
        bernoulliDefectSq σ p + 6 * v * inwardConcaveF a₀ a₁ +
          q * ((3 * p * (σ + 3) - (σ + 7) * a₀) * s₀ + (σ + 1) * s₀ ^ 2 / a₀) +
          p * ((3 * q * (σ + 1) - (σ + 5) * a₁) * s₁ + (σ - 1) * s₁ ^ 2 / a₁) ≤
            supportGapDefect P * h ^ 3) := by
  dsimp only
  set p : ℝ := (P (Ioi (0 : ℝ)) : ℝ)
  set q : ℝ := 1 - p
  set h : ℝ := signScaleH P
  set d : ℝ := Mixture.signGap P
  obtain ⟨hp_pos, hq_pos_c, hpq_add⟩ := hP.signMass_pos_and_add_one
  have hqc : (P (Ioi (0 : ℝ))ᶜ : ℝ) = q := by dsimp [q, p]; linarith
  have hq_pos : 0 < q := by rwa [← hqc]
  have hd_pos : 0 < d := Mixture.signGap_pos hP
  have hh_pos : 0 < h := signScaleH_pos hP
  have hhd : h * d = 1 := signScaleH_mul_signGap hP
  have hc_eq : Mixture.signCenter P = -d * p := Mixture.signCenter_eq_neg_gap_mul_prob hP
  -- Helper pushing `(P : Measure ℝ).restrict S` a.e. bounds to `Mixture.partitionComponent P S`:
  obtain ⟨hp_ne, hq_ne⟩ := hP.sign_partition_masses_ne_zero
  have hae_comp : ∀ (S : Set ℝ) {Q : ℝ → Prop}, P S ≠ 0 →
      (∀ᵐ x ∂(P : Measure ℝ).restrict S, Q x) →
      ∀ᵐ x ∂(Mixture.partitionComponent P S : Measure ℝ), Q x := by
    intro S Q hne hrest
    rw [ae_iff] at hrest ⊢
    have hsmul := congrArg (fun μ : Measure ℝ => μ {x | ¬ Q x}) (Mixture.mass_smul_partitionComponent P S)
    simp only [Measure.smul_apply] at hsmul
    rw [hrest] at hsmul
    exact (smul_eq_zero.mp hsmul).resolve_left hne
  by_cases hzero : (0 : ℝ) ∈ (P : Measure ℝ).support
  · -- Case 1: `0 ∈ supp P`: take `a₀ = p`, `a₁ = q`, `J_o = supportGapJ P`.
    have hb0 : ∀ᵐ u ∂Mixture.negativeSignNoise P, u ≤ p := by
      unfold Mixture.negativeSignNoise Mixture.partitionNoise
      rw [ae_map_iff (by fun_prop) measurableSet_Iic]
      have hae_le0 : ∀ᵐ x ∂(Mixture.partitionComponent P (Ioi (0 : ℝ))ᶜ : Measure ℝ), x ≤ 0 :=
        hae_comp (Ioi 0)ᶜ hq_ne (ae_restrict_of_forall_mem measurableSet_Ioi.compl fun x hx => not_lt.mp hx)
      filter_upwards [hae_le0] with x hx
      rw [hc_eq]
      have : (x - -d * p) / d = x / d + p := by field_simp [hd_pos.ne']; ring
      rw [this]
      exact add_le_of_nonpos_left (div_nonpos_of_nonpos_of_nonneg hx hd_pos.le)
    have hb1 : ∀ᵐ u ∂Mixture.positiveSignNoise P, -q ≤ u := by
      unfold Mixture.positiveSignNoise Mixture.partitionNoise
      rw [ae_map_iff (by fun_prop) measurableSet_Ici]
      have hae_gt0 : ∀ᵐ x ∂(Mixture.partitionComponent P (Ioi (0 : ℝ)) : Measure ℝ), 0 ≤ x :=
        hae_comp (Ioi 0) hp_ne (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx => le_of_lt hx)
      filter_upwards [hae_gt0] with x hx
      rw [hc_eq]
      have : (x - (-d * p + d)) / d = x / d - (1 - p) := by field_simp [hd_pos.ne']; ring
      rw [this]
      dsimp [q]
      linarith [div_nonneg hx hd_pos.le]
    have hJo :
        supportGapJ P ≤
          (centralTPos P ((1 - p - q) / h) - 2 * ((1 - p - q) / h) * centralRPos P ((1 - p - q) / h)) +
            (centralTNeg P ((p - p) / h) - 2 * ((p - p) / h) * centralRNeg P ((p - p) / h)) := by
      have hsub0 : (1 - p - q) / h = 0 := by dsimp [q]; ring
      have hsub1 : (p - p) / h = 0 := by ring
      rw [hsub0, hsub1]
      unfold centralTPos centralTNeg
      simp only [zero_mul, sub_zero, pow_two, mul_zero]
      rw [posThirdMoment_add_negThirdMoment hP]
      exact (hP.supportGapDefect_ge_of_zero_mem_support hzero).1
    have hD_eq :
        (3 + Real.sqrt 10) * thirdAbsoluteMoment P - thirdSignedMoment P -
            3 * (halfAbsMean P * ((p - p) / h + (q - q) / h) ^ 2 + supportGapJ P) =
          supportGapDefect P := by
      unfold supportGapDefect GapFamily.defect supportGapJ
      ring
    refine ⟨p, ⟨hp_pos.le, le_rfl⟩, q, ⟨hq_pos.le, le_rfl⟩, hb0, hb1, ?_, ?_⟩
    · intro σ hσ
      have hhp := physical_defect_halfplane hP le_rfl (by dsimp [q]; exact le_rfl) hb0 hb1 hJo hσ
      dsimp only at hhp
      rwa [hD_eq] at hhp
    · intro σ hσ1 hσ
      have hsc := physical_defect_sharp_scalar hP le_rfl (by dsimp [q]; exact le_rfl) hb0 hb1 hJo hσ1 hσ
      dsimp only at hsc
      rwa [hD_eq] at hsc
  · -- Case 2: `0 ∉ supp P`: unique zero-crossing `BoundedSupportGap P`.
    obtain ⟨g, ⟨hg_l, hg_r⟩, _⟩ := hP.existsUnique_boundedSupportGap_at_zero hzero
    set A : ℝ := -g.left
    set B : ℝ := g.right
    have hA_pos : 0 < A := neg_pos.mpr hg_l
    have hB_pos : 0 < B := hg_r
    set a₀ : ℝ := p - h * A
    set a₁ : ℝ := q - h * B
    have hgap_ae : ∀ᵐ x ∂(P : Measure ℝ), x ≤ -A ∨ B ≤ x :=
      measure_Ioo_eq_zero_iff_ae_le_or_ge.mp (by simpa only [A, B, neg_neg] using g.measure_gap)
    have hb0 : ∀ᵐ u ∂Mixture.negativeSignNoise P, u ≤ a₀ := by
      unfold Mixture.negativeSignNoise Mixture.partitionNoise
      rw [ae_map_iff (by fun_prop) measurableSet_Iic]
      have hrest : ∀ᵐ x ∂(P : Measure ℝ).restrict (Ioi (0 : ℝ))ᶜ,
          (x ≤ -A ∨ B ≤ x) ∧ x ≤ 0 := by
        filter_upwards [ae_restrict_of_ae hgap_ae,
          ae_restrict_of_forall_mem measurableSet_Ioi.compl fun x hx => not_lt.mp hx] with x hx1 hx2
        exact ⟨hx1, hx2⟩
      filter_upwards [hae_comp (Ioi 0)ᶜ hq_ne hrest] with x ⟨hx_or, hx_le0⟩
      have hxA : x ≤ -A := hx_or.resolve_right (by linarith)
      rw [hc_eq]
      have hdiv : (x - -d * p) / d = h * x + p := by
        dsimp [h, d]
        unfold signScaleH
        field_simp [(Mixture.signGap_pos hP).ne']; ring
      rw [hdiv]
      dsimp [a₀]
      have : h * x ≤ -h * A := by nlinarith
      linarith
    have hb1 : ∀ᵐ u ∂Mixture.positiveSignNoise P, -a₁ ≤ u := by
      unfold Mixture.positiveSignNoise Mixture.partitionNoise
      rw [ae_map_iff (by fun_prop) measurableSet_Ici]
      have hrest : ∀ᵐ x ∂(P : Measure ℝ).restrict (Ioi (0 : ℝ)),
          (x ≤ -A ∨ B ≤ x) ∧ 0 < x := by
        filter_upwards [ae_restrict_of_ae hgap_ae,
          ae_restrict_of_forall_mem measurableSet_Ioi fun x hx => hx] with x hx1 hx2
        exact ⟨hx1, hx2⟩
      filter_upwards [hae_comp (Ioi 0) hp_ne hrest] with x ⟨hx_or, hx_gt0⟩
      have hxB : B ≤ x := hx_or.resolve_left (by linarith)
      rw [hc_eq]
      have hdiv : (x - (-d * p + d)) / d = h * x - q := by
        dsimp [h, d, q]
        unfold signScaleH
        field_simp [(Mixture.signGap_pos hP).ne']; ring
      rw [hdiv]
      dsimp [a₁]
      have : h * B ≤ h * x := mul_le_mul_of_nonneg_left hxB hh_pos.le
      linarith
    have ha₀_nn : 0 ≤ a₀ := by
      have hm := integral_mono_ae (Mixture.signNoises_integrable hP).1 (integrable_const a₀) hb0
      rw [(Mixture.signNoises_centered hP).1, integral_const, probReal_univ, one_smul] at hm
      exact hm
    have ha₁_nn : 0 ≤ a₁ := by
      have hm := integral_mono_ae (integrable_const (-a₁)) (Mixture.signNoises_integrable hP).2 hb1
      rw [(Mixture.signNoises_centered hP).2, integral_const, probReal_univ, one_smul] at hm
      linarith
    have ha₀_le : a₀ ≤ p := by dsimp [a₀]; nlinarith
    have ha₁_le : a₁ ≤ q := by dsimp [a₁]; nlinarith
    have hA_id : (p - a₀) / h = A := by dsimp [a₀]; field_simp [hh_pos.ne']; ring
    have hB_id : (1 - p - a₁) / h = B := by dsimp [a₁, q]; field_simp [hh_pos.ne']; ring
    set J_o : ℝ := supportGapJ P - halfAbsMean P * (A + B) ^ 2
    have hrem := (boundedSupportGaps P).central_remainder_bounds hP
      (fun i => i.left_lt_right) g hg_l hg_r
    have hJo :
        J_o ≤
          (centralTPos P ((1 - p - a₁) / h) - 2 * ((1 - p - a₁) / h) * centralRPos P ((1 - p - a₁) / h)) +
            (centralTNeg P ((p - a₀) / h) - 2 * ((p - a₀) / h) * centralRNeg P ((p - a₀) / h)) := by
      rw [hA_id, hB_id]
      simpa only [J_o, supportGapJ, A, B, boundedSupportGaps] using hrem.2
    have hD_eq :
        (3 + Real.sqrt 10) * thirdAbsoluteMoment P - thirdSignedMoment P -
            3 * (halfAbsMean P * ((p - a₀) / h + (q - a₁) / h) ^ 2 + J_o) =
          supportGapDefect P := by
      have hBq : (q - a₁) / h = B := by dsimp [q]; exact hB_id
      rw [hA_id, hBq]
      unfold J_o supportGapDefect GapFamily.defect supportGapJ
      ring
    refine ⟨a₀, ⟨ha₀_nn, ha₀_le⟩, a₁, ⟨ha₁_nn, ha₁_le⟩, hb0, hb1, ?_, ?_⟩
    · intro σ hσ
      have hhp := physical_defect_halfplane hP ha₀_le (by dsimp [q] at ha₁_le; exact ha₁_le) hb0 hb1 hJo hσ
      dsimp only at hhp
      rwa [hD_eq] at hhp
    · intro σ hσ1 hσ
      have hsc := physical_defect_sharp_scalar hP ha₀_le (by dsimp [q] at ha₁_le; exact ha₁_le) hb0 hb1 hJo hσ1 hσ
      dsimp only at hsc
      rwa [hD_eq] at hsc

end BerryEsseen

end
