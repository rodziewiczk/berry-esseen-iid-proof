module

public import BerryEsseen.Certificates.Data.SupportRowsN6Slack
public import BerryEsseen.Probability.FiveToNineLocalization

/-!
# Unconditional-in-`C_5 ≤ C_E` Strict `4097 / 10000` Optimizer Localization at `n = 6`

Bridges `optimalConstant 5 ≤ esseenConstant` (`FiveComplete.lean`) to the strict `4097 / 10000`
localization at `n = 6` (`n6_optimizer_localization_of_pred_esseen`), accounting for the predecessor
contamination term `6 * supportScale 6 * max 0 (esseenConstant - optimalConstant 6) < 1 / 1000`
when `4097 / 10000 ≤ optimalConstant 6`. Once `optimalConstant 6 < 4097 / 10000` is proved,
`n = 7, 8, 9` use `n6_to_9_optimizer_localization_of_ge_4097` directly.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace BerryEsseen

private theorem checkDirectScaleExcess91Nat_sound_six {n : Nat}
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

private theorem checkDirectBetaCapNat_sound_six {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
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

/-- Soundness of `checkDirectSupportRowMeshN6Slack`: under `optimalConstant 5 ≤ esseenConstant` and
`4097 / 10000 ≤ optimalConstant 6`, every `y ∈ (P : Measure ℝ).support` satisfies
`|y| < (R40 : ℝ) / 40`. -/
theorem checkDirectSupportRowMeshN6Slack_sound
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {m R40 H0 : Nat} {r b : URat} {H : ℝ}
    (hcheck : checkDirectSupportRowMeshN6Slack m r b R40 H0 = true)
    (hA : optimalConstant 5 ≤ esseenConstant)
    (hC : (4097 / 10000 : ℝ) ≤ optimalConstant 6)
    (hmax : Real.sqrt ((6 : ℕ) : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P 6 H - gaussianCDF (H / Real.sqrt ((6 : ℕ) : ℝ))) = optimalConstant 6)
    (hρ : thirdAbsoluteMoment P ≤ r.toReal)
    {y : ℝ} (hy : y ∈ (P : Measure ℝ).support) :
    |y| < (R40 : ℝ) / 40 := by
  unfold checkDirectSupportRowMeshN6Slack at hcheck
  cases hbnds : evalDirectSupportBoundsMesh m 6 R40 H0 with
  | none => rw [hbnds] at hcheck; cases hcheck
  | some pairU =>
    rcases pairU with ⟨Upos, Uneg⟩
    rw [hbnds] at hcheck
    obtain ⟨hn2, hR_ge1, hUpos, hUneg⟩ := evalDirectSupportBoundsMesh_sound hbnds
    set slackHi := (DInterval.mul (DInterval.ofURat r) (DInterval.ofURat ⟨1, 1000⟩)).hi
    unfold checkDirectSupportRowWithBounds at hcheck
    dsimp only at hcheck
    simp only [Bool.and_eq_true] at hcheck
    rcases hcheck with ⟨⟨⟨hex_b, hbeta_b⟩, _⟩, ⟨⟨⟨⟨⟨⟨hQ_b, hQ1_b⟩, hQ2_b⟩, hL_b⟩, hL1_b⟩, hmpos_b⟩, hmneg_b⟩⟩
    obtain ⟨_, he_le⟩ := checkDirectScaleExcess91Nat_sound_six hex_b
    obtain ⟨hr_val, hb_val, hb_cap⟩ := checkDirectBetaCapNat_sound_six hP hbeta_b hρ
    let R : ℝ := (R40 : ℝ) / 40
    let c : ℝ := 819 / 2000
    let e : ℝ := 91 / 1000
    let S : ℝ := 27 / 10
    let q : ℝ := 6 / 25000
    have hc_pos : 0 < c := by norm_num [c]
    have hc_le : c ≤ optimalConstant 6 := by dsimp [c]; linarith
    have hc_curv : (1 / 5 : ℝ) - 3 * c < 0 := by norm_num [c]
    have hS_le : supportScale ((6 : ℕ) : ℝ) ≤ S := by
      have hnR1 : (1 : ℝ) < ((6 : ℕ) : ℝ) := by norm_num
      have hsq : (supportScale ((6 : ℕ) : ℝ)) ^ 2 ≤ S ^ 2 := by
        rw [supportScale_sq hnR1]
        norm_num [S]
      nlinarith [supportScale_pos hnR1, show (0 : ℝ) ≤ S by norm_num [S]]
    have hq_nn : 0 ≤ q := by norm_num [q]
    have hq_le : ((6 : ℕ) : ℝ) * max 0 (esseenConstant - optimalConstant 6) ≤ q := by
      have hce_hi : esseenConstant < (40974 / 100000 : ℝ) := certConstCE_upper
      have hmax_le : max 0 (esseenConstant - optimalConstant 6) ≤ (1 / 25000 : ℝ) :=
        max_le (by norm_num) (by linarith)
      have hm := mul_le_mul_of_nonneg_left hmax_le (by norm_num : (0 : ℝ) ≤ ((6 : ℕ) : ℝ))
      dsimp [q]; linarith
    have hrSq_le : r.toReal * S * q ≤ r.toReal * (1 / 1000 : ℝ) := by
      have hSq : S * q ≤ (1 / 1000 : ℝ) := by norm_num [S, q]
      have hm := mul_le_mul_of_nonneg_left hSq r.toReal_nonneg
      linarith
    have hrI := DInterval.mem_ofURat hr_val
    have hbI := DInterval.mem_ofURat hb_val
    have h1000I : (DInterval.ofURat ⟨1, 1000⟩).mem (1 / 1000 : ℝ) := by
      have hm := DInterval.mem_ofURat (q := ⟨1, 1000⟩) (by decide)
      have heq : (⟨1, 1000⟩ : URat).toReal = (1 / 1000 : ℝ) := by unfold URat.toReal; norm_num
      rwa [heq] at hm
    have hslack_mem : (DInterval.mul (DInterval.ofURat r) (DInterval.ofURat ⟨1, 1000⟩)).mem
        (r.toReal * (1 / 1000 : ℝ)) := DInterval.mem_mul hrI h1000I
    have hrSq_le_slack : r.toReal * S * q ≤ slackHi.toReal := hrSq_le.trans hslack_mem.2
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
    have hmpos_neg : Upos.toReal + c * directSupportPolyQ r.toReal b.toReal e R + r.toReal * S * q < 0 := by
      have hlt := (SInt.blt_iff_toReal_lt _ _).mp hmpos_b
      rw [SInt.toReal_add, SInt.toReal_add, SInt.toReal_zero] at hlt
      linarith [hcQR_mem.2, hrSq_le_slack]
    have hmneg_neg : Uneg.toReal + c * directSupportPolyQ r.toReal b.toReal e R + r.toReal * S * q < 0 := by
      have hlt := (SInt.blt_iff_toReal_lt _ _).mp hmneg_b
      rw [SInt.toReal_add, SInt.toReal_add, SInt.toReal_zero] at hlt
      linarith [hcQR_mem.2, hrSq_le_slack]
    obtain ⟨hb_neg, hb_pos⟩ := abs_le.mp hb_cap
    by_contra hge
    have habs : R ≤ |y| := le_of_not_gt hge
    rcases le_or_gt 0 y with hy0 | hy0
    · rw [abs_of_nonneg hy0] at habs
      exact direct_gaussian_support_exclusion_pos hP hn2 hA hmax hc_pos hc_le hρ hb_pos
        hS_le he_le hq_nn hq_le hR_ge1 hQ_neg hQ1_neg hQ2_neg hL_neg hL1_neg hc_curv
        hUpos hmpos_neg habs hy
    · rw [abs_of_neg hy0] at habs
      have hsupp_neg : -(-y) ∈ (P : Measure ℝ).support := by simpa using hy
      exact direct_gaussian_support_exclusion_neg hP hn2 hA hmax hc_pos hc_le hρ
        (by linarith : -signedSecondMoment P ≤ b.toReal)
        hS_le he_le hq_nn hq_le hR_ge1 hQ_neg hQ1_neg hQ2_neg hL_neg hL1_neg hc_curv
        hUneg hmneg_neg habs hsupp_neg

theorem optimalConstant_six_le_501_div_1000_of_pred_esseen
    (hA : optimalConstant 5 ≤ esseenConstant) :
    optimalConstant 6 ≤ (501 / 1000 : ℝ) := by
  have hrec := optimalConstant_le_smoothing_recurrence (n := 6) (by decide)
  dsimp only at hrec
  have hs65 : Real.sqrt (((6 : ℕ) : ℝ) / ((5 : ℕ) : ℝ)) ≤ (11 / 10 : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 11 / 10)]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hs6 : Real.sqrt ((6 : ℕ) : ℝ) ≤ (5 / 2 : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5 / 2)]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hs5 : (11 / 5 : ℝ) ≤ Real.sqrt ((5 : ℕ) : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 11 / 5)]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hce_hi : esseenConstant < (40974 / 100000 : ℝ) := certConstCE_upper
  have ht0 : Real.sqrt (((6 : ℕ) : ℝ) / ((5 : ℕ) : ℝ)) * optimalConstant 5 ≤ (11 / 10 : ℝ) * (40974 / 100000) := by
    rcases le_or_gt 0 (optimalConstant 5) with hC_nn | hC_neg
    · exact mul_le_mul hs65 (hA.trans hce_hi.le) hC_nn (by norm_num)
    · exact (mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _) hC_neg.le).trans (by norm_num)
  have ht1 : Real.sqrt ((6 : ℕ) : ℝ) / (15 * (((5 : ℕ) : ℝ) * Real.sqrt ((5 : ℕ) : ℝ))) ≤
      (5 / 2 : ℝ) / (15 * (5 * (11 / 5))) := by
    exact div_le_div₀ (by norm_num) hs6 (by norm_num) (by linarith)
  have ht2 : 2 * Real.sqrt ((6 : ℕ) : ℝ) / (25 * ((5 : ℕ) : ℝ) ^ 2) ≤
      2 * (5 / 2 : ℝ) / (25 * 25) := by
    exact div_le_div₀ (by norm_num) (by linarith) (by norm_num) (by norm_num)
  push_cast at hrec ht0 ht1 ht2 ⊢
  linarith

private theorem ae_abs_le_of_support_lt_six {P : ProbabilityMeasure ℝ} {R : ℝ}
    (h : ∀ y ∈ (P : Measure ℝ).support, |y| < R) :
    ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ R := by
  have hae_supp : ∀ᵐ x ∂(P : Measure ℝ), x ∈ (P : Measure ℝ).support := by
    rw [ae_iff]
    exact Measure.measure_compl_support
  filter_upwards [hae_supp] with x hx
  exact (h x hx).le

private theorem supTailN5To9A_stepR_six :
    allBoolList (checkStepRadiusTable supportTailRowsN5To9A) supTailN5To9ACover.strips = true := by
  prawitz_kernel_rfl

private theorem supTailN5To9B_constR_six :
    allBoolList (fun s => s.R.valid && URat.leVal ⟨31, 5⟩ s.R) supTailN5To9BCover.strips = true := by
  prawitz_kernel_rfl

/-- **Strict `4097 / 10000` `n = 6` optimizer localization under `optimalConstant 5 ≤ esseenConstant`:**
localizes any attaining `(P, H)` at `n = 6` with `4097 / 10000 ≤ optimalConstant 6` to
`thirdAbsoluteMoment P < 237 / 200`, `optimalConstant 6 ≤ 501 / 1000`, and `StepSupportAtN P 6`. -/
theorem n6_optimizer_localization_of_pred_esseen
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hA : optimalConstant 5 ≤ esseenConstant)
    (hC : (4097 / 10000 : ℝ) ≤ optimalConstant 6)
    {H : ℝ}
    (hmax : Real.sqrt ((6 : ℕ) : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P 6 H - gaussianCDF (H / Real.sqrt ((6 : ℕ) : ℝ))) = optimalConstant 6) :
    thirdAbsoluteMoment P < (237 / 200 : ℝ) ∧
      optimalConstant 6 ≤ (501 / 1000 : ℝ) ∧
      (thirdAbsoluteMoment P ≤ (11 / 10 : ℝ) → ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ (23 / 10 : ℝ)) ∧
      (thirdAbsoluteMoment P ≤ (23 / 20 : ℝ) → ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ (12 / 5 : ℝ)) ∧
      (∀ᵐ x ∂(P : Measure ℝ), |x| ≤ (5 / 2 : ℝ)) := by
  have hρ_lt : thirdAbsoluteMoment P < (237 / 200 : ℝ) := by
    by_contra hge
    have hρ_lo : (237 / 200 : ℝ) ≤ thirdAbsoluteMoment P := not_lt.mp hge
    have hC_le : optimalConstant 6 ≤ normalizedScore P 6 :=
      optimalConstant_le_normalizedScore_of_rawRatio hP (by decide) hmax
    have hlt : normalizedScore P 6 < (4097 / 10000 : ℝ) := by
      rcases le_or_gt (thirdAbsoluteMoment P) (7361 / 4000 : ℝ) with h1 | h1
      · refine hP.normalizedScore_six_to_nine_lt_fourier_cap_of_step_support ⟨by decide, by decide⟩ ?_ ⟨hρ_lo, h1⟩
        intro p hp hrp
        change p ∈ [(⟨6, 5⟩, ⟨13, 5⟩), (⟨7, 5⟩, ⟨3, 1⟩), (⟨3, 2⟩, ⟨16, 5⟩),
          (⟨8, 5⟩, ⟨17, 5⟩), (⟨17, 10⟩, ⟨18, 5⟩), (⟨7361, 4000⟩, ⟨19, 5⟩)] at hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
        · refine ae_abs_le_of_support_lt_six fun y hy => ?_
          have hR : ((104 : Nat) : ℝ) / 40 = (⟨13, 5⟩ : URat).toReal := by norm_num [URat.toReal]
          rw [← hR]; exact checkDirectSupportRowMeshN6Slack_sound hP directSupportRowSlack_n6_6_5_ok hA hC hmax hrp hy
        · refine ae_abs_le_of_support_lt_six fun y hy => ?_
          have hR : ((120 : Nat) : ℝ) / 40 = (⟨3, 1⟩ : URat).toReal := by norm_num [URat.toReal]
          rw [← hR]; exact checkDirectSupportRowMeshN6Slack_sound hP directSupportRowSlack_n6_7_5_ok hA hC hmax hrp hy
        · refine ae_abs_le_of_support_lt_six fun y hy => ?_
          have hR : ((128 : Nat) : ℝ) / 40 = (⟨16, 5⟩ : URat).toReal := by norm_num [URat.toReal]
          rw [← hR]; exact checkDirectSupportRowMeshN6Slack_sound hP directSupportRowSlack_n6_3_2_ok hA hC hmax hrp hy
        · refine ae_abs_le_of_support_lt_six fun y hy => ?_
          have hR : ((136 : Nat) : ℝ) / 40 = (⟨17, 5⟩ : URat).toReal := by norm_num [URat.toReal]
          rw [← hR]; exact checkDirectSupportRowMeshN6Slack_sound hP directSupportRowSlack_n6_8_5_ok hA hC hmax hrp hy
        · refine ae_abs_le_of_support_lt_six fun y hy => ?_
          have hR : ((144 : Nat) : ℝ) / 40 = (⟨18, 5⟩ : URat).toReal := by norm_num [URat.toReal]
          rw [← hR]; exact checkDirectSupportRowMeshN6Slack_sound hP directSupportRowSlack_n6_17_10_ok hA hC hmax hrp hy
        · refine ae_abs_le_of_support_lt_six fun y hy => ?_
          have hR : ((152 : Nat) : ℝ) / 40 = (⟨19, 5⟩ : URat).toReal := by norm_num [URat.toReal]
          rw [← hR]; exact checkDirectSupportRowMeshN6Slack_sound hP directSupportRowSlack_n6_7361_4000_ok hA hC hmax hrp hy
      · rcases le_or_gt (thirdAbsoluteMoment P) (3 : ℝ) with h2 | h2
        · have hn_mem : (6 : ℕ) ∈ supTailN5To9ACover.ns := by simp [supTailN5To9ACover]
          have hlo : supTailN5To9ACover.rhoStart.toReal = (7361 / 4000 : ℝ) := by
            change (URat.mk 7361 4000).toReal = (7361 / 4000 : ℝ); norm_num [URat.toReal]
          have hhi : supTailN5To9ACover.rhoEnd.toReal = (3 : ℝ) := by
            change (URat.mk 3 1).toReal = (3 : ℝ); norm_num [URat.toReal]
          have htgt : supTailN5To9ACover.target.toReal = (4097 / 10000 : ℝ) := by
            change (URat.mk 4097 10000).toReal = (4097 / 10000 : ℝ); norm_num [URat.toReal]
          have hρ' : thirdAbsoluteMoment P ∈
              Set.Icc supTailN5To9ACover.rhoStart.toReal supTailN5To9ACover.rhoEnd.toReal := by
            rw [hlo, hhi]; exact ⟨h1.le, h2⟩
          rw [← htgt]
          refine hP.normalizedScore_lt_of_checkSupportCoverSpec_stepR
            supTailN5To9ACover_ok supTailN5To9A_stepR_six hn_mem hρ' ?_
          intro p hp hrp
          change p ∈ [(⟨2, 1⟩, ⟨41, 10⟩), (⟨9, 4⟩, ⟨9, 2⟩), (⟨5, 2⟩, ⟨49, 10⟩), (⟨3, 1⟩, ⟨57, 10⟩)] at hp
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl
          · refine ae_abs_le_of_support_lt_six fun y hy => ?_
            have hR : ((164 : Nat) : ℝ) / 40 = (⟨41, 10⟩ : URat).toReal := by norm_num [URat.toReal]
            rw [← hR]; exact checkDirectSupportRowMeshN6Slack_sound hP directSupportRowSlack_n6_2_1_ok hA hC hmax hrp hy
          · refine ae_abs_le_of_support_lt_six fun y hy => ?_
            have hR : ((180 : Nat) : ℝ) / 40 = (⟨9, 2⟩ : URat).toReal := by norm_num [URat.toReal]
            rw [← hR]; exact checkDirectSupportRowMeshN6Slack_sound hP directSupportRowSlack_n6_9_4_ok hA hC hmax hrp hy
          · refine ae_abs_le_of_support_lt_six fun y hy => ?_
            have hR : ((196 : Nat) : ℝ) / 40 = (⟨49, 10⟩ : URat).toReal := by norm_num [URat.toReal]
            rw [← hR]; exact checkDirectSupportRowMeshN6Slack_sound hP directSupportRowSlack_n6_5_2_ok hA hC hmax hrp hy
          · refine ae_abs_le_of_support_lt_six fun y hy => ?_
            have hR : ((228 : Nat) : ℝ) / 40 = (⟨57, 10⟩ : URat).toReal := by norm_num [URat.toReal]
            rw [← hR]; exact checkDirectSupportRowMeshN6Slack_sound hP directSupportRowSlack_n6_3_1_ok hA hC hmax hrp hy
        · rcases le_or_gt (thirdAbsoluteMoment P) (33 / 10 : ℝ) with h3 | h3
          · have hn_mem : (6 : ℕ) ∈ supTailN5To9BCover.ns := by simp [supTailN5To9BCover]
            have hlo : supTailN5To9BCover.rhoStart.toReal = (3 : ℝ) := by
              change (URat.mk 3 1).toReal = (3 : ℝ); norm_num [URat.toReal]
            have hhi : supTailN5To9BCover.rhoEnd.toReal = (33 / 10 : ℝ) := by
              change (URat.mk 33 10).toReal = (33 / 10 : ℝ); norm_num [URat.toReal]
            have htgt : supTailN5To9BCover.target.toReal = (4097 / 10000 : ℝ) := by
              change (URat.mk 4097 10000).toReal = (4097 / 10000 : ℝ); norm_num [URat.toReal]
            have h3_u : thirdAbsoluteMoment P ≤ (⟨33, 10⟩ : URat).toReal := by
              unfold URat.toReal; push_cast; linarith
            have hae : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ (⟨31, 5⟩ : URat).toReal := by
              refine ae_abs_le_of_support_lt_six fun y hy => ?_
              have hR : ((248 : Nat) : ℝ) / 40 = (⟨31, 5⟩ : URat).toReal := by norm_num [URat.toReal]
              rw [← hR]
              exact checkDirectSupportRowMeshN6Slack_sound hP directSupportRowSlack_n6_33_10_ok hA hC hmax h3_u hy
            have hρ' : thirdAbsoluteMoment P ∈
                Set.Icc supTailN5To9BCover.rhoStart.toReal supTailN5To9BCover.rhoEnd.toReal := by
              rw [hlo, hhi]; exact ⟨h2.le, h3⟩
            rw [← htgt]
            exact hP.normalizedScore_lt_of_checkSupportCoverSpec_constR
              supTailN5To9BCover_ok supTailN5To9B_constR_six (by decide) hn_mem hae hρ'
          · have hcant : (5420 / 4097 : ℝ) * Real.sqrt ((6 : ℕ) : ℝ) < 33 / 10 := by
              rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 33 / 10),
                ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5420 / 4097), ← Real.sqrt_mul (by norm_num)]
              exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
            exact hP.normalizedScore_lt_fourier_cap_of_cantelli (by decide) (hcant.trans h3)
    linarith
  have hs_11_10 : thirdAbsoluteMoment P ≤ (11 / 10 : ℝ) → ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ (23 / 10 : ℝ) := by
    intro hr
    have hr_u : thirdAbsoluteMoment P ≤ (⟨11, 10⟩ : URat).toReal := by unfold URat.toReal; push_cast; linarith
    refine ae_abs_le_of_support_lt_six fun y hy => ?_
    have hR : ((92 : Nat) : ℝ) / 40 = (23 / 10 : ℝ) := by norm_num
    rw [← hR]; exact checkDirectSupportRowMeshN6Slack_sound hP directSupportRowSlack_n6_11_10_ok hA hC hmax hr_u hy
  have hs_23_20 : thirdAbsoluteMoment P ≤ (23 / 20 : ℝ) → ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ (12 / 5 : ℝ) := by
    intro hr
    have hr_u : thirdAbsoluteMoment P ≤ (⟨23, 20⟩ : URat).toReal := by unfold URat.toReal; push_cast; linarith
    refine ae_abs_le_of_support_lt_six fun y hy => ?_
    have hR : ((96 : Nat) : ℝ) / 40 = (12 / 5 : ℝ) := by norm_num
    rw [← hR]; exact checkDirectSupportRowMeshN6Slack_sound hP directSupportRowSlack_n6_23_20_ok hA hC hmax hr_u hy
  have hs_237_200 : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ (5 / 2 : ℝ) := by
    have hr_u : thirdAbsoluteMoment P ≤ (⟨237, 200⟩ : URat).toReal := by
      unfold URat.toReal; push_cast; linarith [hρ_lt]
    refine ae_abs_le_of_support_lt_six fun y hy => ?_
    have hR : ((100 : Nat) : ℝ) / 40 = (5 / 2 : ℝ) := by norm_num
    rw [← hR]; exact checkDirectSupportRowMeshN6Slack_sound hP directSupportRowSlack_n6_237_200_ok hA hC hmax hr_u hy
  exact ⟨hρ_lt, optimalConstant_six_le_501_div_1000_of_pred_esseen hA, hs_11_10, hs_23_20, hs_237_200⟩

end BerryEsseen

end
