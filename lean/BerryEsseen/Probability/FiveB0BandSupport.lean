module

public import BerryEsseen.Certificates.FiveCount002InitialDefs
public import BerryEsseen.Certificates.FiveCount002Helpers
public import BerryEsseen.Probability.FourSummand

/-!
# Right-Boundary Exclusion (`p ≥ 63 / 100`), Parameterized One-Sided Direct-Gaussian Ray Tables, and Universal Root-Box Verifier (`FiveB0BandSupport`)

Supplies the band-level moment and support infrastructure shared across `B0` (`panels 040..099`)
and reusable on `BN`, `B2`, and `B3`:

1. **Public signwise Cauchy–Schwarz & Bernoulli variance moment bounds (`Section 1`):**
   - `StandardizedLaw.signwise_cs_pos_of_prob_le`, `StandardizedLaw.signwise_cs_neg_of_prob_ge`,
     and `StandardizedLaw.halfAbsMean_sq_le_prob_mul_compl` (`halfAbsMean P ^ 2 ≤ p * (1 - p)`,
     retaining arbitrary zero atoms `P {0} ≥ 0`).
2. **Unconditional right-boundary exclusion `p ≥ 63 / 100` in `B0` (`Section 2`):**
   - `n5_B0_thirdAbsoluteMoment_gt_11_div_10_of_prob_ge_63_div_100`, `n5_B0_prob_lt_63_div_100`,
     and `n5_B0_ge_63_div_100_no_attaining_maximizer` rule out all `37` panels `063..099`
     (`[63 / 100, 1)`) across `B0`.
3. **Parameterized one-sided direct-Gaussian support ray checkers & `B0` ray tables (`Section 3`):**
   - `checkOneSidedSupportRayNeg` (`bLo ≤ β ⟹ -R < y` via `Uneg`) and
     `checkOneSidedSupportRayPos` (`β ≤ bHi ⟹ y < R` via `Upos`), proved sound for arbitrary
     `n ≥ 2` and `r : URat` (`checkOneSidedSupportRayNeg_sound`, `checkOneSidedSupportRayPos_sound`),
     with negative controls (`R = 1` rejected).
   - Verifies the 8-row `B0` tables `b0NegRaySpecs` (`b0NegRaySpecs_ok`) and `b0PosRaySpecs`
     (`b0PosRaySpecs_ok`), together with cellwise `DInterval` and panelwise `URat` selectors
     (`selectCellRnegDI`, `selectCellRposDI`, `selectRayURatNeg`, `selectRayURatPos`).
4. **Universal `DInterval` Cauchy–Schwarz moment root-box verifier (`Section 4`):**
   - `checkMomentRootBox` and `checkMomentRootBox_sound` certify `Box4.mem` on `(ρ, β, γ, m)` for
     any `StandardizedLaw P` with `(P (Ioi 0) : ℝ) ∈ [pL, pU]` and `ρ ∈ [rhoMin, rhoHi]`, plus a
     corrupted-box rejection test (`checkMomentRootBox_rejects_corrupted`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace BerryEsseen

/-! ## 1. Signwise Cauchy–Schwarz and Variance Bounds on `StandardizedLaw` -/

private theorem probMeasure_coe_eq_measureReal_band (P : ProbabilityMeasure ℝ) (S : Set ℝ) :
    (P S : ℝ) = (P : Measure ℝ).real S := by
  rw [Measure.real, ← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure, ENNReal.coe_toReal]

/-- Positive-side signwise Cauchy–Schwarz inequality `(a^2 + (1 - a)^2)^2 ≤ (pU * a) * ρ^2` under
`(P (Ioi 0) : ℝ) ≤ pU` (retaining arbitrary zero atoms `P {0} ≥ 0`). -/
theorem StandardizedLaw.signwise_cs_pos_of_prob_le {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) {pU : ℝ} (hpU : (P (Ioi (0 : ℝ)) : ℝ) ≤ pU) :
    (posSecondMoment P ^ 2 + (1 - posSecondMoment P) ^ 2) ^ 2 ≤
      (pU * posSecondMoment P) * thirdAbsoluteMoment P ^ 2 := by
  set a := posSecondMoment P
  set m := halfAbsMean P
  set ρ := thirdAbsoluteMoment P
  have ha_pos : 0 < a := hP.pos_and_neg_secondMoment_pos.1
  have han_eq : negSecondMoment P = 1 - a := by
    linarith [posSecondMoment_add_negSecondMoment hP]
  have hm_rho : a ^ 2 + (1 - a) ^ 2 ≤ m * ρ := by
    have h1 := hP.posSecondMoment_sq_le
    have h2 := hP.negSecondMoment_sq_le
    rw [han_eq] at h2
    dsimp [a, m, ρ] at h2 ⊢
    rw [← posThirdMoment_add_negThirdMoment hP, mul_add]
    linarith
  have hsq_mrho : (a ^ 2 + (1 - a) ^ 2) ^ 2 ≤ m ^ 2 * ρ ^ 2 := by
    have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ a ^ 2 + (1 - a) ^ 2) hm_rho 2
    linarith [show (m * ρ) ^ 2 = m ^ 2 * ρ ^ 2 by ring]
  have hp_real : (P : Measure ℝ).real (Ioi 0) ≤ pU := by
    rwa [← probMeasure_coe_eq_measureReal_band P (Ioi 0)]
  have hm_sq_pos : m ^ 2 ≤ pU * a :=
    hP.halfAbsMean_sq_le_pos_prob_mul_second.trans
      (mul_le_mul_of_nonneg_right hp_real ha_pos.le)
  exact hsq_mrho.trans (mul_le_mul_of_nonneg_right hm_sq_pos (sq_nonneg ρ))

/-- Negative-side signwise Cauchy–Schwarz inequality `(a^2 + (1 - a)^2)^2 ≤ ((1 - pL) * (1 - a)) * ρ^2`
under `pL ≤ (P (Ioi 0) : ℝ)` (retaining arbitrary zero atoms `P {0} ≥ 0`). -/
theorem StandardizedLaw.signwise_cs_neg_of_prob_ge {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) {pL : ℝ} (hpL : pL ≤ (P (Ioi (0 : ℝ)) : ℝ)) :
    (posSecondMoment P ^ 2 + (1 - posSecondMoment P) ^ 2) ^ 2 ≤
      ((1 - pL) * (1 - posSecondMoment P)) * thirdAbsoluteMoment P ^ 2 := by
  set a := posSecondMoment P
  set m := halfAbsMean P
  set ρ := thirdAbsoluteMoment P
  have ha_neg : 0 < negSecondMoment P := hP.pos_and_neg_secondMoment_pos.2
  have han_eq : negSecondMoment P = 1 - a := by
    linarith [posSecondMoment_add_negSecondMoment hP]
  have hm_rho : a ^ 2 + (1 - a) ^ 2 ≤ m * ρ := by
    have h1 := hP.posSecondMoment_sq_le
    have h2 := hP.negSecondMoment_sq_le
    rw [han_eq] at h2
    dsimp [a, m, ρ] at h2 ⊢
    rw [← posThirdMoment_add_negThirdMoment hP, mul_add]
    linarith
  have hsq_mrho : (a ^ 2 + (1 - a) ^ 2) ^ 2 ≤ m ^ 2 * ρ ^ 2 := by
    have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ a ^ 2 + (1 - a) ^ 2) hm_rho 2
    linarith [show (m * ρ) ^ 2 = m ^ 2 * ρ ^ 2 by ring]
  have hp_real : pL ≤ (P : Measure ℝ).real (Ioi 0) := by
    rwa [← probMeasure_coe_eq_measureReal_band P (Ioi 0)]
  have hq_le : (P : Measure ℝ).real (Iio 0) ≤ 1 - pL := by
    have hmono : (P : Measure ℝ).real (Iio 0) ≤ (P : Measure ℝ).real (Ioi 0)ᶜ :=
      measureReal_mono fun _ hx => not_lt.mpr (le_of_lt hx)
    have hcompl : (P : Measure ℝ).real (Ioi 0)ᶜ = 1 - (P : Measure ℝ).real (Ioi 0) := by
      rw [measureReal_compl measurableSet_Ioi, probReal_univ]
    linarith
  have hm_sq_neg : m ^ 2 ≤ (1 - pL) * (1 - a) := by
    have h := hP.halfAbsMean_sq_le_neg_prob_mul_second
    rw [han_eq] at h ha_neg
    exact h.trans (mul_le_mul_of_nonneg_right hq_le ha_neg.le)
  exact hsq_mrho.trans (mul_le_mul_of_nonneg_right hm_sq_neg (sq_nonneg ρ))

/-- Exact Bernoulli variance bound `halfAbsMean P ^ 2 ≤ p * (1 - p)` where `p = (P (Ioi 0) : ℝ)`
(allowing arbitrary zero atoms `P {0} ≥ 0`). -/
theorem StandardizedLaw.halfAbsMean_sq_le_prob_mul_compl {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) :
    halfAbsMean P ^ 2 ≤ (P (Ioi (0 : ℝ)) : ℝ) * (1 - (P (Ioi (0 : ℝ)) : ℝ)) := by
  set p := (P (Ioi (0 : ℝ)) : ℝ)
  set a := posSecondMoment P
  set an := negSecondMoment P
  have hp_eq : p = (P : Measure ℝ).real (Ioi 0) := probMeasure_coe_eq_measureReal_band P (Ioi 0)
  have hp_nn : 0 ≤ p := by rw [hp_eq]; exact measureReal_nonneg
  have hp_le1 : p ≤ 1 := by
    rw [hp_eq]
    have hle := measureReal_mono (μ := (P : Measure ℝ)) (subset_univ (Ioi (0 : ℝ)))
    rwa [probReal_univ] at hle
  have h1mp_nn : 0 ≤ 1 - p := by linarith
  have hpos : halfAbsMean P ^ 2 ≤ p * a := by
    rw [hp_eq]; exact hP.halfAbsMean_sq_le_pos_prob_mul_second
  have hq_le : (P : Measure ℝ).real (Iio 0) ≤ 1 - p := by
    have hmono : (P : Measure ℝ).real (Iio 0) ≤ (P : Measure ℝ).real (Ioi 0)ᶜ :=
      measureReal_mono fun _ hx => not_lt.mpr (le_of_lt hx)
    have hcompl : (P : Measure ℝ).real (Ioi 0)ᶜ = 1 - (P : Measure ℝ).real (Ioi 0) := by
      rw [measureReal_compl measurableSet_Ioi, probReal_univ]
    linarith [hp_eq]
  have han_pos : 0 < an := hP.pos_and_neg_secondMoment_pos.2
  have hneg : halfAbsMean P ^ 2 ≤ (1 - p) * an :=
    hP.halfAbsMean_sq_le_neg_prob_mul_second.trans
      (mul_le_mul_of_nonneg_right hq_le han_pos.le)
  have hsum : a + an = 1 := posSecondMoment_add_negSecondMoment hP
  have h1 := mul_le_mul_of_nonneg_left hpos h1mp_nn
  have h2 := mul_le_mul_of_nonneg_left hneg hp_nn
  calc halfAbsMean P ^ 2
      = (1 - p) * halfAbsMean P ^ 2 + p * halfAbsMean P ^ 2 := by ring
    _ ≤ (1 - p) * (p * a) + p * ((1 - p) * an) := add_le_add h1 h2
    _ = p * (1 - p) * (a + an) := by ring
    _ = p * (1 - p) := by rw [hsum]; ring

/-! ## 2. Elementary Right-Boundary Impossibility (`p ≥ 63 / 100` in `B0`) -/

/-- **Unconditional strict third-moment floor `(11 / 10 : ℝ) < thirdAbsoluteMoment P` when
`(63 / 100 : ℝ) ≤ (P (Ioi 0) : ℝ)`:**
every `StandardizedLaw P` (allowing arbitrary zero atoms `P {0} ≥ 0`) with positive-half mass at
least `63 / 100` lies strictly outside `B0` (`thirdAbsoluteMoment P > 11 / 10`). -/
theorem n5_B0_thirdAbsoluteMoment_gt_11_div_10_of_prob_ge_63_div_100
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hp : (63 / 100 : ℝ) ≤ (P (Ioi (0 : ℝ)) : ℝ)) :
    (11 / 10 : ℝ) < thirdAbsoluteMoment P := by
  set b := 1 - posSecondMoment P
  set ρ := thirdAbsoluteMoment P
  have hb_pos : 0 < b := by
    have han := hP.pos_and_neg_secondMoment_pos.2
    linarith [posSecondMoment_add_negSecondMoment hP]
  have hcs_raw := hP.signwise_cs_neg_of_prob_ge hp
  have hcs : ((1 - b) ^ 2 + b ^ 2) ^ 2 ≤ ((37 / 100 : ℝ) * b) * ρ ^ 2 := by
    have h1 : posSecondMoment P = 1 - b := by dsimp [b]; ring
    have h2 : (1 - (63 / 100 : ℝ)) * b = (37 / 100 : ℝ) * b := by ring
    rw [h1] at hcs_raw
    simpa [b, h2] using hcs_raw
  set u := b - (607 / 1000 : ℝ)
  have hsos : 0 < ((1 - b) ^ 2 + b ^ 2) ^ 2 - (11 / 10 : ℝ) ^ 2 * ((37 / 100 : ℝ) * b) := by
    have hid : ((1 - b) ^ 2 + b ^ 2) ^ 2 - (11 / 10 : ℝ) ^ 2 * ((37 / 100 : ℝ) * b) =
        4 * u ^ 2 * (u + 107 / 500) ^ 2 +
        (261449 / 125000 : ℝ) * (u - 6207 / 261449000) ^ 2 +
        (109051503773151 / 65362250000000000 : ℝ) := by
      dsimp [u]; ring
    rw [hid]
    positivity
  have hlt_mul : ((37 / 100 : ℝ) * b) * (11 / 10 : ℝ) ^ 2 < ((37 / 100 : ℝ) * b) * ρ ^ 2 := by
    linarith
  have hlt_sq : (11 / 10 : ℝ) ^ 2 < ρ ^ 2 :=
    lt_of_mul_lt_mul_left hlt_mul (by positivity)
  have hρ_nn : 0 ≤ ρ := thirdAbsoluteMoment_nonneg P
  nlinarith

/-- Contrapositive probability ceiling across `B0`: every `StandardizedLaw P` with
`thirdAbsoluteMoment P ≤ 11 / 10` satisfies `(P (Ioi (0 : ℝ)) : ℝ) < 63 / 100`. -/
theorem n5_B0_prob_lt_63_div_100
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hρ_hi : thirdAbsoluteMoment P ≤ 11 / 10) :
    (P (Ioi (0 : ℝ)) : ℝ) < (63 / 100 : ℝ) := by
  by_contra hge_not
  have hgt := n5_B0_thirdAbsoluteMoment_gt_11_div_10_of_prob_ge_63_div_100 hP (not_lt.mp hge_not)
  linarith

/-- Exclusion of attaining `n = 5` maximizers across `63 / 100 ≤ (P (Ioi 0) : ℝ)` in `B0`
(panels `063..099`). -/
theorem n5_B0_ge_63_div_100_no_attaining_maximizer
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (_hC5 : esseenConstant < optimalConstant 5)
    {H : ℝ}
    (_hmax : Real.sqrt (5 : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P 5 H - gaussianCDF (H / Real.sqrt (5 : ℝ))) = optimalConstant 5)
    (hp : (63 / 100 : ℝ) ≤ (P (Ioi (0 : ℝ)) : ℝ))
    (hρ_hi : thirdAbsoluteMoment P ≤ 11 / 10) : False := by
  linarith [n5_B0_prob_lt_63_div_100 hP hρ_hi, hp]

/-! ## 3. Parameterized One-Sided Direct-Gaussian Support Ray Checkers and `B0` Ray Tables -/

/-- Exact signed negation on `SRat`. -/
@[inline] def SRat.negate (q : SRat) : SRat :=
  ⟨!q.neg, q.num, q.den⟩

theorem SRat.valid_negate (q : SRat) : (SRat.negate q).valid = q.valid := rfl

theorem SRat.toReal_negate (q : SRat) : (SRat.negate q).toReal = -q.toReal := by
  unfold SRat.negate SRat.toReal
  cases q.neg <;> simp

private theorem scaleExcess91_sound {n : Nat}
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

/-- Checks the 5 polynomial ray gates and the signed margin `Ubound + c * Q(r, B, e, R) < 0`
at `c = 819 / 2000`, `e = 91 / 1000`, `R = R40 / 40` for signed moment parameter `B : SRat`. -/
def checkDirectRayGatesDI (r : URat) (B : SRat) (R40 : Nat) (Ubound : SInt) : Bool :=
  r.valid && B.valid && Nat.ble 40 R40 &&
    (let rI := DInterval.ofURat r
     let bI := DInterval.ofSRat B
     let RI := DInterval.ofURat ⟨R40, 40⟩
     let cI := DInterval.ofURat ⟨819, 2000⟩
     let eI := DInterval.ofURat ⟨91, 1000⟩
     let R2 := DInterval.sq RI
     let R3 := DInterval.pow RI 3
     let QR :=
       DInterval.add
         (DInterval.add
           (DInterval.add (DInterval.neg R3)
             (DInterval.mul (DInterval.mul (DInterval.ofURat ⟨3, 2⟩) rI) R2))
           (DInterval.mulNat 3 (DInterval.mul bI RI)))
         (DInterval.mul rI eI)
     let Q1R :=
       DInterval.add
         (DInterval.add (DInterval.neg (DInterval.mulNat 3 R2))
           (DInterval.mulNat 3 (DInterval.mul rI RI)))
         (DInterval.mulNat 3 bI)
     let Q2R :=
       DInterval.add (DInterval.neg (DInterval.mulNat 6 RI)) (DInterval.mulNat 3 rI)
     let LR :=
       DInterval.add
         (DInterval.mul (DInterval.ofURat ⟨2, 5⟩)
           (DInterval.add (DInterval.add (DInterval.divNat R2 2) (DInterval.ofURat ⟨1, 2⟩)) eI))
         (DInterval.mul cI Q1R)
     let L1R :=
       DInterval.add
         (DInterval.mul (DInterval.ofURat ⟨2, 5⟩) RI)
         (DInterval.mul cI Q2R)
     let cQR := DInterval.mul cI QR
     SInt.blt QR.hi SInt.zero &&
       SInt.blt Q1R.hi SInt.zero &&
       SInt.blt Q2R.hi SInt.zero &&
       SInt.blt LR.hi SInt.zero &&
       SInt.blt L1R.hi SInt.zero &&
       SInt.blt (SInt.add Ubound cQR.hi) SInt.zero)

private theorem checkDirectRayGatesDI_sound {r : URat} {B : SRat} {R40 : Nat} {Ubound : SInt}
    (h : checkDirectRayGatesDI r B R40 Ubound = true) :
    let R : ℝ := (R40 : ℝ) / 40
    let c : ℝ := 819 / 2000
    let e : ℝ := 91 / 1000
    directSupportPolyQ r.toReal B.toReal e R < 0 ∧
      directSupportPolyQ1 r.toReal B.toReal R < 0 ∧
      directSupportPolyQ2 r.toReal R < 0 ∧
      directSupportPolyL c r.toReal B.toReal e R < 0 ∧
      directSupportPolyL1 c r.toReal R < 0 ∧
      Ubound.toReal + c * directSupportPolyQ r.toReal B.toReal e R < 0 := by
  unfold checkDirectRayGatesDI at h
  dsimp only at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨hr_val, hB_val⟩, _⟩, ⟨⟨⟨⟨⟨hQ_b, hQ1_b⟩, hQ2_b⟩, hL_b⟩, hL1_b⟩, hm_b⟩⟩
  let R : ℝ := (R40 : ℝ) / 40
  let c : ℝ := 819 / 2000
  let e : ℝ := 91 / 1000
  have hrI := DInterval.mem_ofURat hr_val
  have hbI := DInterval.mem_ofSRat hB_val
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
          (DInterval.mulNat 3 (DInterval.mul (DInterval.ofSRat B) (DInterval.ofURat ⟨R40, 40⟩))))
        (DInterval.mul (DInterval.ofURat r) (DInterval.ofURat ⟨91, 1000⟩))).mem
        (directSupportPolyQ r.toReal B.toReal e R) := by
    have hm := DInterval.mem_add
      (DInterval.mem_add
        (DInterval.mem_add (DInterval.mem_neg hR3) (DInterval.mem_mul (DInterval.mem_mul h32I hrI) hR2))
        (DInterval.mem_mulNat 3 (DInterval.mem_mul hbI hRI)))
      (DInterval.mem_mul hrI heI)
    have heq :
        -(R ^ 3) + (3 / 2 : ℝ) * r.toReal * R ^ 2 + ((3 : Nat) : ℝ) * (B.toReal * R) +
            r.toReal * e =
          directSupportPolyQ r.toReal B.toReal e R := by
      unfold directSupportPolyQ; push_cast; ring
    rwa [heq] at hm
  have hQ1R_mem :
      (DInterval.add
        (DInterval.add (DInterval.neg (DInterval.mulNat 3 (DInterval.sq (DInterval.ofURat ⟨R40, 40⟩))))
          (DInterval.mulNat 3 (DInterval.mul (DInterval.ofURat r) (DInterval.ofURat ⟨R40, 40⟩))))
        (DInterval.mulNat 3 (DInterval.ofSRat B))).mem
        (directSupportPolyQ1 r.toReal B.toReal R) := by
    have hm := DInterval.mem_add
      (DInterval.mem_add (DInterval.mem_neg (DInterval.mem_mulNat 3 hR2))
        (DInterval.mem_mulNat 3 (DInterval.mem_mul hrI hRI)))
      (DInterval.mem_mulNat 3 hbI)
    have heq :
        -(((3 : Nat) : ℝ) * R ^ 2) + ((3 : Nat) : ℝ) * (r.toReal * R) + ((3 : Nat) : ℝ) * B.toReal =
          directSupportPolyQ1 r.toReal B.toReal R := by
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
      (2 / 5 : ℝ) * (R ^ 2 / ((2 : Nat) : ℝ) + 1 / 2 + e) + c * directSupportPolyQ1 r.toReal B.toReal R =
        directSupportPolyL c r.toReal B.toReal e R := by
    unfold directSupportPolyL; push_cast; rfl
  rw [hLR_eq] at hLR_mem
  have hL1R_mem := DInterval.mem_add (DInterval.mem_mul h25I hRI) (DInterval.mem_mul hcI hQ2R_mem)
  have hL1R_eq :
      (2 / 5 : ℝ) * R + c * directSupportPolyQ2 r.toReal R = directSupportPolyL1 c r.toReal R := rfl
  rw [hL1R_eq] at hL1R_mem
  have hcQR_mem := DInterval.mem_mul hcI hQR_mem
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hlt := (SInt.blt_iff_toReal_lt _ _).mp hQ_b
    rw [SInt.toReal_zero] at hlt
    exact hQR_mem.2.trans_lt hlt
  · have hlt := (SInt.blt_iff_toReal_lt _ _).mp hQ1_b
    rw [SInt.toReal_zero] at hlt
    exact hQ1R_mem.2.trans_lt hlt
  · have hlt := (SInt.blt_iff_toReal_lt _ _).mp hQ2_b
    rw [SInt.toReal_zero] at hlt
    exact hQ2R_mem.2.trans_lt hlt
  · have hlt := (SInt.blt_iff_toReal_lt _ _).mp hL_b
    rw [SInt.toReal_zero] at hlt
    exact hLR_mem.2.trans_lt hlt
  · have hlt := (SInt.blt_iff_toReal_lt _ _).mp hL1_b
    rw [SInt.toReal_zero] at hlt
    exact hL1R_mem.2.trans_lt hlt
  · have hlt := (SInt.blt_iff_toReal_lt _ _).mp hm_b
    rw [SInt.toReal_add, SInt.toReal_zero] at hlt
    dsimp [c, e, R] at hcQR_mem ⊢
    linarith only [hlt, hcQR_mem.2]

/-- Pure `Bool` checker certifying negative-ray exclusion `(-∞, -R40 / 40]` under
`bLo.toReal ≤ signedSecondMoment P` (uses `Uneg` and `Bneg = -bLo`). -/
def checkOneSidedSupportRayNeg (n : Nat) (r : URat) (bLo : SRat) (R40 H0 : Nat) : Bool :=
  checkDirectScaleExcess91Nat n &&
    match evalDirectSupportBounds n R40 H0 with
    | none => false
    | some (_, Uneg) => checkDirectRayGatesDI r (SRat.negate bLo) R40 Uneg

/-- Pure `Bool` checker certifying positive-ray exclusion `[R40 / 40, +∞)` under
`signedSecondMoment P ≤ bHi.toReal` (uses `Upos` and `Bpos = bHi`). -/
def checkOneSidedSupportRayPos (n : Nat) (r : URat) (bHi : SRat) (R40 H0 : Nat) : Bool :=
  checkDirectScaleExcess91Nat n &&
    match evalDirectSupportBounds n R40 H0 with
    | none => false
    | some (Upos, _) => checkDirectRayGatesDI r bHi R40 Upos

/-- Soundness of `checkOneSidedSupportRayNeg`: under `bLo.toReal ≤ signedSecondMoment P`, every
`y ∈ (P : Measure ℝ).support` satisfies `-((R40 : ℝ) / 40) < y`. -/
theorem checkOneSidedSupportRayNeg_sound
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n R40 H0 : Nat} {r : URat} {bLo : SRat} {H : ℝ}
    (hcheck : checkOneSidedSupportRayNeg n r bLo R40 H0 = true)
    (hA : optimalConstant (n - 1) ≤ esseenConstant)
    (hC : esseenConstant < optimalConstant n)
    (hmax : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n)
    (hρ : thirdAbsoluteMoment P ≤ r.toReal)
    (hβ : bLo.toReal ≤ signedSecondMoment P)
    {y : ℝ} (hy : y ∈ (P : Measure ℝ).support) :
    -((R40 : ℝ) / 40) < y := by
  unfold checkOneSidedSupportRayNeg at hcheck
  rw [Bool.and_eq_true] at hcheck
  obtain ⟨hex_b, hrest⟩ := hcheck
  obtain ⟨hn2, he_le⟩ := scaleExcess91_sound hex_b
  cases hbnds : evalDirectSupportBounds n R40 H0 with
  | none => rw [hbnds] at hrest; cases hrest
  | some pairU =>
    rcases pairU with ⟨Upos, Uneg⟩
    rw [hbnds] at hrest
    obtain ⟨_, hR_ge1, _, hUneg⟩ := evalDirectSupportBounds_sound hbnds
    obtain ⟨hQ, hQ1, hQ2, hL, hL1, hm⟩ := checkDirectRayGatesDI_sound hrest
    rw [SRat.toReal_negate] at hQ hQ1 hL hm
    have hc_le : (819 / 2000 : ℝ) ≤ optimalConstant n := by
      linarith [certConstCE_lower, hC]
    have hq0 : (n : ℝ) * max 0 (esseenConstant - optimalConstant n) ≤ 0 := by
      rw [max_eq_left (by linarith [hC])]; simp
    by_contra hle_not
    have hv : (R40 : ℝ) / 40 ≤ -y := by linarith [not_lt.mp hle_not]
    have hsupp : -(-y) ∈ (P : Measure ℝ).support := by rwa [neg_neg]
    exact direct_gaussian_support_exclusion_neg hP hn2 hA hmax
      (by norm_num : (0 : ℝ) < 819 / 2000) hc_le hρ
      (by linarith [hβ] : -signedSecondMoment P ≤ -bLo.toReal)
      le_rfl he_le le_rfl hq0 hR_ge1 hQ hQ1 hQ2 hL hL1
      (by norm_num : (1 / 5 : ℝ) - 3 * (819 / 2000) < 0) hUneg
      (by simpa using hm) hv hsupp

/-- Soundness of `checkOneSidedSupportRayPos`: under `signedSecondMoment P ≤ bHi.toReal`, every
`y ∈ (P : Measure ℝ).support` satisfies `y < (R40 : ℝ) / 40`. -/
theorem checkOneSidedSupportRayPos_sound
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n R40 H0 : Nat} {r : URat} {bHi : SRat} {H : ℝ}
    (hcheck : checkOneSidedSupportRayPos n r bHi R40 H0 = true)
    (hA : optimalConstant (n - 1) ≤ esseenConstant)
    (hC : esseenConstant < optimalConstant n)
    (hmax : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n)
    (hρ : thirdAbsoluteMoment P ≤ r.toReal)
    (hβ : signedSecondMoment P ≤ bHi.toReal)
    {y : ℝ} (hy : y ∈ (P : Measure ℝ).support) :
    y < (R40 : ℝ) / 40 := by
  unfold checkOneSidedSupportRayPos at hcheck
  rw [Bool.and_eq_true] at hcheck
  obtain ⟨hex_b, hrest⟩ := hcheck
  obtain ⟨hn2, he_le⟩ := scaleExcess91_sound hex_b
  cases hbnds : evalDirectSupportBounds n R40 H0 with
  | none => rw [hbnds] at hrest; cases hrest
  | some pairU =>
    rcases pairU with ⟨Upos, Uneg⟩
    rw [hbnds] at hrest
    obtain ⟨_, hR_ge1, hUpos, _⟩ := evalDirectSupportBounds_sound hbnds
    obtain ⟨hQ, hQ1, hQ2, hL, hL1, hm⟩ := checkDirectRayGatesDI_sound hrest
    have hc_le : (819 / 2000 : ℝ) ≤ optimalConstant n := by
      linarith [certConstCE_lower, hC]
    have hq0 : (n : ℝ) * max 0 (esseenConstant - optimalConstant n) ≤ 0 := by
      rw [max_eq_left (by linarith [hC])]; simp
    by_contra hge_not
    have hv : (R40 : ℝ) / 40 ≤ y := not_lt.mp hge_not
    exact direct_gaussian_support_exclusion_pos hP hn2 hA hmax
      (by norm_num : (0 : ℝ) < 819 / 2000) hc_le hρ hβ
      le_rfl he_le le_rfl hq0 hR_ge1 hQ hQ1 hQ2 hL hL1
      (by norm_num : (1 / 5 : ℝ) - 3 * (819 / 2000) < 0) hUpos
      (by simpa using hm) hv hy

/-- Certified 8-row `B0` (`n = 5`, `r = 11 / 10`) negative-ray table `(bLo, R40)` certifying
`bLo ≤ β ⟹ -(R40 / 40) < y` on `R ∈ {7/5, 3/2, 8/5, 17/10, 9/5, 19/10, 2, 21/10}`. -/
def b0NegRaySpecs : List (SRat × Nat) :=
  [(⟨false, 211, 1000⟩, 56),
   (⟨false, 77, 500⟩,   60),
   (⟨false, 93, 1000⟩,  64),
   (⟨false, 7, 250⟩,    68),
   (⟨true, 19, 500⟩,    72),
   (⟨true, 53, 500⟩,    76),
   (⟨true, 22, 125⟩,    80),
   (⟨true, 251, 1000⟩,  84)]

/-- Certified 8-row `B0` (`n = 5`, `r = 11 / 10`) positive-ray table `(bHi, R40)` certifying
`β ≤ bHi ⟹ y < R40 / 40` on `R ∈ {7/5, 3/2, 8/5, 17/10, 9/5, 19/10, 2, 21/10}`. -/
def b0PosRaySpecs : List (SRat × Nat) :=
  [(⟨true, 87, 500⟩,    56),
   (⟨true, 63, 500⟩,    60),
   (⟨true, 3, 40⟩,      64),
   (⟨true, 23, 1000⟩,   68),
   (⟨false, 3, 100⟩,    72),
   (⟨false, 21, 250⟩,   76),
   (⟨false, 141, 1000⟩, 80),
   (⟨false, 203, 1000⟩, 84)]

/-- Verifies a list of negative-ray specs `(bLo, R40)` at `(n, r, H0)`. -/
def checkNegRayTable (n : Nat) (r : URat) (H0 : Nat) (rays : List (SRat × Nat)) : Bool :=
  match rays with
  | [] => true
  | (bLo, R40) :: rest =>
    bLo.valid && checkOneSidedSupportRayNeg n r bLo R40 H0 && checkNegRayTable n r H0 rest

/-- Verifies a list of positive-ray specs `(bHi, R40)` at `(n, r, H0)`. -/
def checkPosRayTable (n : Nat) (r : URat) (H0 : Nat) (rays : List (SRat × Nat)) : Bool :=
  match rays with
  | [] => true
  | (bHi, R40) :: rest =>
    bHi.valid && checkOneSidedSupportRayPos n r bHi R40 H0 && checkPosRayTable n r H0 rest

/-- Kernel verification of all 8 `B0` negative-ray specs (`n = 5, r = 11 / 10, H0 = 16`). -/
theorem b0NegRaySpecs_ok : checkNegRayTable 5 ⟨11, 10⟩ 16 b0NegRaySpecs = true := by
  prawitz_kernel_rfl

/-- Kernel verification of all 8 `B0` positive-ray specs (`n = 5, r = 11 / 10, H0 = 16`). -/
theorem b0PosRaySpecs_ok : checkPosRayTable 5 ⟨11, 10⟩ 16 b0PosRaySpecs = true := by
  prawitz_kernel_rfl

/-- Corrupted-ray negative control: claiming radius `R = 1` (`R40 = 40`) on either ray is rejected. -/
theorem oneSidedSupportRay_rejects_corrupted :
    checkOneSidedSupportRayNeg 5 ⟨11, 10⟩ ⟨false, 211, 1000⟩ 40 16 = false ∧
    checkOneSidedSupportRayPos 5 ⟨11, 10⟩ ⟨true, 87, 500⟩ 40 16 = false := by
  exact ⟨by prawitz_kernel_eq_rfl, by prawitz_kernel_eq_rfl⟩

/-- Cellwise `DInterval` negative-radius selector: returns the first `ofURat ⟨R40, 40⟩` in `rays`
sharper than `fb` whose `bLo` threshold satisfies `(ofSRat bLo).hi ≤ blS`, falling back to `fb`. -/
def selectCellRnegDI (rays : List (SRat × Nat)) (blS : SInt) (fb : DInterval) : DInterval :=
  match rays with
  | [] => fb
  | (bLo, R40) :: rest =>
    let radI := DInterval.ofURat ⟨R40, 40⟩
    if SInt.ble (DInterval.ofSRat bLo).hi blS && SInt.blt radI.hi fb.hi then
      radI
    else
      selectCellRnegDI rest blS fb

/-- Cellwise `DInterval` positive-radius selector: returns the first `ofURat ⟨R40, 40⟩` in `rays`
sharper than `fb` whose `bHi` threshold satisfies `buS ≤ (ofSRat bHi).lo`, falling back to `fb`. -/
def selectCellRposDI (rays : List (SRat × Nat)) (buS : SInt) (fb : DInterval) : DInterval :=
  match rays with
  | [] => fb
  | (bHi, R40) :: rest =>
    let radI := DInterval.ofURat ⟨R40, 40⟩
    if SInt.ble buS (DInterval.ofSRat bHi).lo && SInt.blt radI.hi fb.hi then
      radI
    else
      selectCellRposDI rest buS fb

/-- Soundness of `selectCellRnegDI`: whenever `rays` passes `checkNegRayTable n r H0` and
`blS.toReal ≤ signedSecondMoment P`, the selected `DInterval` encloses a positive radius `rNegTrue`
satisfying `-rNegTrue ≤ y` on `support P`. -/
theorem selectCellRnegDI_sound
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n H0 : Nat} {r : URat} {H : ℝ} {rays : List (SRat × Nat)}
    (htab : checkNegRayTable n r H0 rays = true)
    (hA : optimalConstant (n - 1) ≤ esseenConstant)
    (hC : esseenConstant < optimalConstant n)
    (hmax : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n)
    (hρ : thirdAbsoluteMoment P ≤ r.toReal)
    {blS : SInt} (hbl : blS.toReal ≤ signedSecondMoment P)
    {fb : DInterval} {rFb : ℝ} (hfb_mem : fb.mem rFb) (hfb_pos : 0 < rFb)
    (hfb_supp : ∀ y ∈ (P : Measure ℝ).support, -rFb ≤ y) :
    ∃ rTrue : ℝ, (selectCellRnegDI rays blS fb).mem rTrue ∧ 0 < rTrue ∧
      (∀ y ∈ (P : Measure ℝ).support, -rTrue ≤ y) := by
  induction rays with
  | nil => exact ⟨rFb, hfb_mem, hfb_pos, hfb_supp⟩
  | cons hd rest ih =>
    rcases hd with ⟨bLo, R40⟩
    unfold checkNegRayTable at htab
    simp only [Bool.and_eq_true] at htab
    obtain ⟨⟨hbLo_val, hray_ok⟩, hrest_ok⟩ := htab
    unfold selectCellRnegDI
    by_cases hcond :
        (SInt.ble (DInterval.ofSRat bLo).hi blS &&
          SInt.blt (DInterval.ofURat ⟨R40, 40⟩).hi fb.hi) = true
    · simp only [hcond, ↓reduceIte]
      rw [Bool.and_eq_true] at hcond
      have hb_le : bLo.toReal ≤ signedSecondMoment P := by
        have h1 := (DInterval.mem_ofSRat hbLo_val).2
        have h2 := (SInt.ble_iff_toReal_le _ _).mp hcond.1
        linarith
      have hR_mem : (DInterval.ofURat ⟨R40, 40⟩).mem ((R40 : ℝ) / 40) := by
        simpa [URat.toReal] using DInterval.mem_ofURat (q := ⟨R40, 40⟩) rfl
      have hR_pos : 0 < (R40 : ℝ) / 40 := by
        unfold checkOneSidedSupportRayNeg at hray_ok
        rw [Bool.and_eq_true] at hray_ok
        cases hbnds : evalDirectSupportBounds n R40 H0 with
        | none => rw [hbnds] at hray_ok; cases hray_ok.2
        | some p => linarith [(evalDirectSupportBounds_sound hbnds).2.1]
      exact ⟨(R40 : ℝ) / 40, hR_mem, hR_pos, fun y hy =>
        (checkOneSidedSupportRayNeg_sound hP hray_ok hA hC hmax hρ hb_le hy).le⟩
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
      exact ih hrest_ok

/-- Soundness of `selectCellRposDI`: whenever `rays` passes `checkPosRayTable n r H0` and
`signedSecondMoment P ≤ buS.toReal`, the selected `DInterval` encloses a positive radius `rPosTrue`
satisfying `y ≤ rPosTrue` on `support P`. -/
theorem selectCellRposDI_sound
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n H0 : Nat} {r : URat} {H : ℝ} {rays : List (SRat × Nat)}
    (htab : checkPosRayTable n r H0 rays = true)
    (hA : optimalConstant (n - 1) ≤ esseenConstant)
    (hC : esseenConstant < optimalConstant n)
    (hmax : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n)
    (hρ : thirdAbsoluteMoment P ≤ r.toReal)
    {buS : SInt} (hbu : signedSecondMoment P ≤ buS.toReal)
    {fb : DInterval} {rFb : ℝ} (hfb_mem : fb.mem rFb) (hfb_pos : 0 < rFb)
    (hfb_supp : ∀ y ∈ (P : Measure ℝ).support, y ≤ rFb) :
    ∃ rTrue : ℝ, (selectCellRposDI rays buS fb).mem rTrue ∧ 0 < rTrue ∧
      (∀ y ∈ (P : Measure ℝ).support, y ≤ rTrue) := by
  induction rays with
  | nil => exact ⟨rFb, hfb_mem, hfb_pos, hfb_supp⟩
  | cons hd rest ih =>
    rcases hd with ⟨bHi, R40⟩
    unfold checkPosRayTable at htab
    simp only [Bool.and_eq_true] at htab
    obtain ⟨⟨hbHi_val, hray_ok⟩, hrest_ok⟩ := htab
    unfold selectCellRposDI
    by_cases hcond :
        (SInt.ble buS (DInterval.ofSRat bHi).lo &&
          SInt.blt (DInterval.ofURat ⟨R40, 40⟩).hi fb.hi) = true
    · simp only [hcond, ↓reduceIte]
      rw [Bool.and_eq_true] at hcond
      have hb_le : signedSecondMoment P ≤ bHi.toReal := by
        have h1 := (DInterval.mem_ofSRat hbHi_val).1
        have h2 := (SInt.ble_iff_toReal_le _ _).mp hcond.1
        linarith
      have hR_mem : (DInterval.ofURat ⟨R40, 40⟩).mem ((R40 : ℝ) / 40) := by
        simpa [URat.toReal] using DInterval.mem_ofURat (q := ⟨R40, 40⟩) rfl
      have hR_pos : 0 < (R40 : ℝ) / 40 := by
        unfold checkOneSidedSupportRayPos at hray_ok
        rw [Bool.and_eq_true] at hray_ok
        cases hbnds : evalDirectSupportBounds n R40 H0 with
        | none => rw [hbnds] at hray_ok; cases hray_ok.2
        | some p => linarith [(evalDirectSupportBounds_sound hbnds).2.1]
      exact ⟨(R40 : ℝ) / 40, hR_mem, hR_pos, fun y hy =>
        (checkOneSidedSupportRayPos_sound hP hray_ok hA hC hmax hρ hb_le hy).le⟩
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
      exact ih hrest_ok

/-- Exact `URat` negative-radius selector from acquired `blOut : SRat`. -/
def selectRayURatNeg (rays : List (SRat × Nat)) (blOut : SRat) (fb : URat) : URat :=
  match rays with
  | [] => fb
  | (bLo, R40) :: rest =>
    let rad : URat := ⟨R40, 40⟩
    if SRat.leVal bLo blOut && URat.ltVal rad fb then rad
    else selectRayURatNeg rest blOut fb

/-- Exact `URat` positive-radius selector from acquired `buOut : SRat`. -/
def selectRayURatPos (rays : List (SRat × Nat)) (buOut : SRat) (fb : URat) : URat :=
  match rays with
  | [] => fb
  | (bHi, R40) :: rest =>
    let rad : URat := ⟨R40, 40⟩
    if SRat.leVal buOut bHi && URat.ltVal rad fb then rad
    else selectRayURatPos rest buOut fb

theorem selectRayURatNeg_sound
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n H0 : Nat} {r fb : URat} {H : ℝ} {rays : List (SRat × Nat)} {blOut : SRat}
    (htab : checkNegRayTable n r H0 rays = true)
    (hbl_val : blOut.valid = true) (hfb_val : fb.valid = true)
    (hA : optimalConstant (n - 1) ≤ esseenConstant)
    (hC : esseenConstant < optimalConstant n)
    (hmax : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n)
    (hρ : thirdAbsoluteMoment P ≤ r.toReal)
    (hbl : blOut.toReal ≤ signedSecondMoment P)
    (hfb_pos : 0 < fb.toReal)
    (hfb_supp : ∀ y ∈ (P : Measure ℝ).support, -fb.toReal ≤ y) :
    let out := selectRayURatNeg rays blOut fb
    out.valid = true ∧ 0 < out.toReal ∧ (∀ y ∈ (P : Measure ℝ).support, -out.toReal ≤ y) := by
  induction rays with
  | nil => exact ⟨hfb_val, hfb_pos, hfb_supp⟩
  | cons hd rest ih =>
    rcases hd with ⟨bLo, R40⟩
    unfold checkNegRayTable at htab
    simp only [Bool.and_eq_true] at htab
    obtain ⟨⟨hbLo_val, hray_ok⟩, hrest_ok⟩ := htab
    unfold selectRayURatNeg
    by_cases hcond : (SRat.leVal bLo blOut && URat.ltVal ⟨R40, 40⟩ fb) = true
    · simp only [hcond, ↓reduceIte]
      rw [Bool.and_eq_true] at hcond
      have hb_le : bLo.toReal ≤ signedSecondMoment P :=
        (SRat.toReal_le_of_leVal hbLo_val hbl_val hcond.1).trans hbl
      have hR_pos : 0 < (⟨R40, 40⟩ : URat).toReal := by
        unfold checkOneSidedSupportRayNeg at hray_ok
        rw [Bool.and_eq_true] at hray_ok
        cases hbnds : evalDirectSupportBounds n R40 H0 with
        | none => rw [hbnds] at hray_ok; cases hray_ok.2
        | some p =>
          have h1 := (evalDirectSupportBounds_sound hbnds).2.1
          unfold URat.toReal; linarith
      exact ⟨rfl, hR_pos, fun y hy => by
        have hlt := checkOneSidedSupportRayNeg_sound hP hray_ok hA hC hmax hρ hb_le hy
        unfold URat.toReal; linarith⟩
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
      exact ih hrest_ok

theorem selectRayURatPos_sound
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n H0 : Nat} {r fb : URat} {H : ℝ} {rays : List (SRat × Nat)} {buOut : SRat}
    (htab : checkPosRayTable n r H0 rays = true)
    (hbu_val : buOut.valid = true) (hfb_val : fb.valid = true)
    (hA : optimalConstant (n - 1) ≤ esseenConstant)
    (hC : esseenConstant < optimalConstant n)
    (hmax : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n)
    (hρ : thirdAbsoluteMoment P ≤ r.toReal)
    (hbu : signedSecondMoment P ≤ buOut.toReal)
    (hfb_pos : 0 < fb.toReal)
    (hfb_supp : ∀ y ∈ (P : Measure ℝ).support, y ≤ fb.toReal) :
    let out := selectRayURatPos rays buOut fb
    out.valid = true ∧ 0 < out.toReal ∧ (∀ y ∈ (P : Measure ℝ).support, y ≤ out.toReal) := by
  induction rays with
  | nil => exact ⟨hfb_val, hfb_pos, hfb_supp⟩
  | cons hd rest ih =>
    rcases hd with ⟨bHi, R40⟩
    unfold checkPosRayTable at htab
    simp only [Bool.and_eq_true] at htab
    obtain ⟨⟨hbHi_val, hray_ok⟩, hrest_ok⟩ := htab
    unfold selectRayURatPos
    by_cases hcond : (SRat.leVal buOut bHi && URat.ltVal ⟨R40, 40⟩ fb) = true
    · simp only [hcond, ↓reduceIte]
      rw [Bool.and_eq_true] at hcond
      have hb_le : signedSecondMoment P ≤ bHi.toReal :=
        hbu.trans (SRat.toReal_le_of_leVal hbu_val hbHi_val hcond.1)
      have hR_pos : 0 < (⟨R40, 40⟩ : URat).toReal := by
        unfold checkOneSidedSupportRayPos at hray_ok
        rw [Bool.and_eq_true] at hray_ok
        cases hbnds : evalDirectSupportBounds n R40 H0 with
        | none => rw [hbnds] at hray_ok; cases hray_ok.2
        | some p =>
          have h1 := (evalDirectSupportBounds_sound hbnds).2.1
          unfold URat.toReal; linarith
      exact ⟨rfl, hR_pos, fun y hy => by
        have hlt := checkOneSidedSupportRayPos_sound hP hray_ok hA hC hmax hρ hb_le hy
        unfold URat.toReal; linarith⟩
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
      exact ih hrest_ok

/-! ## 4. Universal `DInterval` Cauchy–Schwarz Moment Root-Box Verifier -/

/-- Helper checking `c1^2 < 4 * c2 * c0` for `(x^2 + (1 - x)^2)^2 - K * x` expanded around `a0`. -/
def checkQuarticRhoSOS (pSideI rlI a0I : DInterval) : Bool :=
  let oneI := DInterval.ofNat 1
  let KI := DInterval.mul pSideI (DInterval.sq rlI)
  let c2I :=
    DInterval.add
      (DInterval.sub (DInterval.mulNat 8 (DInterval.sq a0I)) (DInterval.mulNat 8 a0I))
      (DInterval.ofNat 4)
  let c1I :=
    DInterval.sub
      (DInterval.sub
        (DInterval.add
          (DInterval.sub (DInterval.mulNat 16 (DInterval.pow a0I 3))
            (DInterval.mulNat 24 (DInterval.sq a0I)))
          (DInterval.mulNat 16 a0I))
        (DInterval.ofNat 4))
      KI
  let c0I :=
    DInterval.sub
      (DInterval.sq (DInterval.add (DInterval.sq a0I) (DInterval.sq (DInterval.sub oneI a0I))))
      (DInterval.mul KI a0I)
  SInt.blt (DInterval.sq c1I).hi (DInterval.mulNat 4 (DInterval.mul c2I c0I)).lo

/-- Universal `Bool` verifier certifying `Box4.mem box ρ β γ m` for every `StandardizedLaw P` with
`(P (Ioi 0) : ℝ) ∈ [pL, pU]` and `ρ ∈ [rhoMin, rhoHi]`. -/
def checkMomentRootBox (pL pU rhoMin rhoHi a0 bpLo bnLo : URat) (box : Box4) : Bool :=
  pL.valid && pU.valid && URat.leVal pL pU && URat.leVal pU ⟨1, 1⟩ &&
  rhoMin.valid && rhoHi.valid && URat.leVal rhoMin rhoHi &&
  a0.valid && bpLo.valid && bnLo.valid && box.valid &&
  URat.leVal rhoHi box.ru &&
  (let oneI := DInterval.ofNat 1
   let pL_I := DInterval.ofURat pL
   let pU_I := DInterval.ofURat pU
   let qU_I := DInterval.sub oneI pL_I
   let rHi_I := DInterval.ofURat rhoHi
   let rl_I := DInterval.ofURat box.rl
   let a0_I := DInterval.ofURat a0
   let bl_I := DInterval.ofSRat box.bl
   let bu_I := DInterval.ofSRat box.bu
   let gl_I := DInterval.ofSRat box.gl
   let gu_I := DInterval.ofSRat box.gu
   let ml_I := DInterval.ofURat box.ml
   let mu_I := DInterval.ofURat box.mu
   let bp_I := DInterval.ofURat bpLo
   let bn_I := DInterval.ofURat bnLo
   let rhoLoOk :=
     URat.leVal box.rl rhoMin ||
     checkQuarticRhoSOS pU_I rl_I a0_I ||
     checkQuarticRhoSOS qU_I rl_I a0_I
   let Cpos_I := DInterval.mulNat 2 (DInterval.mul pU_I (DInterval.sq rHi_I))
   let Gpos_I :=
     DInterval.sub (DInterval.sq (DInterval.add oneI (DInterval.sq bl_I)))
       (DInterval.mul Cpos_I (DInterval.add oneI bl_I))
   let Dpos_I := DInterval.mulNat 4 (DInterval.mul bl_I (DInterval.add oneI (DInterval.sq bl_I)))
   let betaLoOk := SInt.blt SInt.zero Gpos_I.lo && SInt.ble Dpos_I.hi Cpos_I.lo
   let Cneg_I := DInterval.mulNat 2 (DInterval.mul qU_I (DInterval.sq rHi_I))
   let Gneg_I :=
     DInterval.sub (DInterval.sq (DInterval.add oneI (DInterval.sq bu_I)))
       (DInterval.mul Cneg_I (DInterval.sub oneI bu_I))
   let Dneg_I :=
     DInterval.neg (DInterval.mulNat 4 (DInterval.mul bu_I (DInterval.add oneI (DInterval.sq bu_I))))
   let betaHiOk := SInt.blt SInt.zero Gneg_I.lo && SInt.ble Dneg_I.hi Cneg_I.lo
   let bminS := SInt.maxZero (SInt.max bl_I.lo (SInt.negate bu_I.hi))
   let mLoOk :=
     SInt.ble (DInterval.mulNat 2 (DInterval.mul rHi_I ml_I)).hi
       (DInterval.add oneI (DInterval.sq ⟨bminS, bminS⟩)).lo
   let mHiOk :=
     SInt.ble (DInterval.ofURat ⟨1, 4⟩).hi (DInterval.sq mu_I).lo ||
     (URat.leVal pU ⟨1, 2⟩ &&
       SInt.ble (DInterval.mul pU_I (DInterval.sub oneI pU_I)).hi (DInterval.sq mu_I).lo) ||
     (URat.leVal ⟨1, 2⟩ pL &&
       SInt.ble (DInterval.mul pL_I qU_I).hi (DInterval.sq mu_I).lo)
   let aL_I := DInterval.divNat (DInterval.add oneI bl_I) 2
   let anL_I := DInterval.divNat (DInterval.sub oneI bu_I) 2
   let bpOk :=
     SInt.ble SInt.zero aL_I.lo &&
     SInt.ble (DInterval.mul pU_I (DInterval.sq bp_I)).hi (DInterval.pow aL_I 3).lo
   let bnOk :=
     SInt.ble SInt.zero anL_I.lo &&
     SInt.ble (DInterval.mul qU_I (DInterval.sq bn_I)).hi (DInterval.pow anL_I 3).lo
   let gLoOk :=
     SInt.ble gl_I.hi (DInterval.neg rHi_I).lo ||
     SInt.ble gl_I.hi (DInterval.sub (DInterval.mulNat 2 bp_I) rHi_I).lo
   let gHiOk :=
     SInt.ble rHi_I.hi gu_I.lo ||
     SInt.ble (DInterval.sub rHi_I (DInterval.mulNat 2 bn_I)).hi gu_I.lo
   rhoLoOk && betaLoOk && betaHiOk && mLoOk && mHiOk && bpOk && bnOk && gLoOk && gHiOk)

section IrreducibleRootBox

private theorem mem_one_nat : (DInterval.ofNat 1).mem (1 : ℝ) := by
  simpa using DInterval.mem_ofNat 1

private theorem mem_four_nat : (DInterval.ofNat 4).mem (4 : ℝ) := by
  simpa using DInterval.mem_ofNat 4

private theorem mem_qtr_urat : (DInterval.ofURat ⟨1, 4⟩).mem (1 / 4 : ℝ) := by
  have hm := DInterval.mem_ofURat (q := ⟨1, 4⟩) (by decide)
  have heq : (⟨1, 4⟩ : URat).toReal = (1 / 4 : ℝ) := by unfold URat.toReal; norm_num
  rwa [heq] at hm

private theorem pU_le_one_of_leVal {pU : URat} (hv : pU.valid = true)
    (hle : URat.leVal pU ⟨1, 1⟩ = true) : pU.toReal ≤ 1 := by
  have h := URat.toReal_le_of_leVal hv (by decide) hle
  simpa [URat.toReal] using h

private theorem pU_le_half_of_leVal {pU : URat} (hv : pU.valid = true)
    (hle : URat.leVal pU ⟨1, 2⟩ = true) : pU.toReal ≤ 1 / 2 := by
  have h := URat.toReal_le_of_leVal hv (by decide) hle
  simpa [URat.toReal] using h

private theorem half_le_pL_of_leVal {pL : URat} (hv : pL.valid = true)
    (hle : URat.leVal ⟨1, 2⟩ pL = true) : 1 / 2 ≤ pL.toReal := by
  have h := URat.toReal_le_of_leVal (by decide) hv hle
  simpa [URat.toReal] using h

attribute [local irreducible]
  DInterval.add DInterval.sub DInterval.mul DInterval.mulNat DInterval.divNat
  DInterval.sq DInterval.pow DInterval.neg DInterval.ofURat DInterval.ofSRat DInterval.ofNat
  SInt.ble SInt.blt SInt.max SInt.maxZero SInt.negate
  URat.valid SRat.valid URat.leVal SRat.leVal

private theorem checkQuarticRhoSOS_sound {pSideI rlI a0I : DInterval} {pSide rl a0 x : ℝ}
    (hp : pSideI.mem pSide) (hrl : rlI.mem rl) (ha0 : a0I.mem a0)
    (hchk : checkQuarticRhoSOS pSideI rlI a0I = true) :
    pSide * rl ^ 2 * x < (x ^ 2 + (1 - x) ^ 2) ^ 2 := by
  unfold checkQuarticRhoSOS at hchk
  dsimp only at hchk
  have hone := mem_one_nat
  have h4 := mem_four_nat
  have hKI := DInterval.mem_mul hp (DInterval.mem_sq hrl)
  have hc2I := DInterval.mem_add
    (DInterval.mem_sub (DInterval.mem_mulNat 8 (DInterval.mem_sq ha0)) (DInterval.mem_mulNat 8 ha0))
    h4
  have hc1I := DInterval.mem_sub
    (DInterval.mem_sub
      (DInterval.mem_add
        (DInterval.mem_sub (DInterval.mem_mulNat 16 (DInterval.mem_pow ha0 3))
          (DInterval.mem_mulNat 24 (DInterval.mem_sq ha0)))
        (DInterval.mem_mulNat 16 ha0))
      h4)
    hKI
  have hc0I := DInterval.mem_sub
    (DInterval.mem_sq (DInterval.mem_add (DInterval.mem_sq ha0)
      (DInterval.mem_sq (DInterval.mem_sub hone ha0))))
    (DInterval.mem_mul hKI ha0)
  set K := pSide * rl ^ 2
  set c2 := (8 : ℝ) * a0 ^ 2 - 8 * a0 + 4
  set c1 := (16 : ℝ) * a0 ^ 3 - 24 * a0 ^ 2 + 16 * a0 - 4 - K
  set c0 := (a0 ^ 2 + (1 - a0) ^ 2) ^ 2 - K * a0
  have hc2_pos : 0 < c2 := by
    have : c2 = 8 * (a0 - 1 / 2) ^ 2 + 2 := by dsimp [c2]; ring
    rw [this]; positivity
  have hc1_sq := DInterval.mem_sq hc1I
  have h4c2c0 := DInterval.mem_mulNat 4 (DInterval.mem_mul hc2I hc0I)
  have hdisc : c1 ^ 2 < 4 * c2 * c0 := by
    have hlt := (SInt.blt_iff_toReal_lt _ _).mp hchk
    push_cast at hc1_sq h4c2c0
    linarith only [hlt, hc1_sq.2, h4c2c0.1]
  set u := x - a0
  have hid :
      4 * c2 * ((x ^ 2 + (1 - x) ^ 2) ^ 2 - K * x) =
        16 * c2 * u ^ 2 * (u + 2 * a0 - 1) ^ 2 + (2 * c2 * u + c1) ^ 2 +
          (4 * c2 * c0 - c1 ^ 2) := by
    dsimp [u, c2, c1, c0]; ring
  have hpos_rhs : 0 < 4 * c2 * ((x ^ 2 + (1 - x) ^ 2) ^ 2 - K * x) := by
    rw [hid]
    have h1 : 0 ≤ 16 * c2 * u ^ 2 * (u + 2 * a0 - 1) ^ 2 := by positivity
    have h2 : 0 ≤ (2 * c2 * u + c1) ^ 2 := sq_nonneg _
    linarith only [h1, h2, hdisc]
  have hpos_diff : 0 < (x ^ 2 + (1 - x) ^ 2) ^ 2 - K * x :=
    pos_of_mul_pos_right hpos_rhs (by positivity : 0 ≤ 4 * c2)
  dsimp [K] at hpos_diff
  linarith only [hpos_diff]

/-- Soundness of `checkMomentRootBox`: certifies `box.valid = true` and `box.mem ρ β γ m` for any
`StandardizedLaw P` with `(P (Ioi 0) : ℝ) ∈ [pL.toReal, pU.toReal]` and
`thirdAbsoluteMoment P ∈ [rhoMin.toReal, rhoHi.toReal]`. -/
theorem checkMomentRootBox_sound
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {pL pU rhoMin rhoHi a0 bpLo bnLo : URat} {box : Box4}
    (hchk : checkMomentRootBox pL pU rhoMin rhoHi a0 bpLo bnLo box = true)
    (hp : (P (Ioi (0 : ℝ)) : ℝ) ∈ Icc pL.toReal pU.toReal)
    (hρ_lo : rhoMin.toReal ≤ thirdAbsoluteMoment P)
    (hρ_hi : thirdAbsoluteMoment P ≤ rhoHi.toReal) :
    box.valid = true ∧
      box.mem (thirdAbsoluteMoment P) (signedSecondMoment P) (thirdSignedMoment P)
        (halfAbsMean P) := by
  unfold checkMomentRootBox at hchk
  dsimp only at hchk
  simp only [Bool.and_eq_true] at hchk
  rcases hchk with
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hpL_v, hpU_v⟩, hpLU⟩, hpU1⟩, hrMin_v⟩, hrHi_v⟩, _⟩, ha0_v⟩, hbp_v⟩, hbn_v⟩,
      hbox_v⟩, hru_ge⟩,
     ⟨⟨⟨⟨⟨⟨⟨⟨hrhoLo, hbetaLo⟩, hbetaHi⟩, hmLo⟩, hmHi⟩, hbpOk⟩, hbnOk⟩, hgLo⟩, hgHi⟩⟩
  have hb_v := hbox_v
  unfold Box4.valid at hb_v
  simp only [Bool.and_eq_true] at hb_v
  rcases hb_v with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hrl_v, hru_v⟩, hbl_v⟩, hbu_v⟩, hgl_v⟩, hgu_v⟩, hml_v⟩, hmu_v⟩, _⟩, _⟩, _⟩, _⟩
  set ρ := thirdAbsoluteMoment P
  set β := signedSecondMoment P
  set γ := thirdSignedMoment P
  set m := halfAbsMean P
  set a := posSecondMoment P
  set an := negSecondMoment P
  set bp := posThirdMoment P
  set bn := negThirdMoment P
  obtain ⟨ha_pos, han_pos⟩ := hP.pos_and_neg_secondMoment_pos
  obtain ⟨hbp_pos, hbn_pos⟩ := hP.pos_and_neg_thirdMoment_pos
  have ha_eq : a = (1 + β) / 2 := posSecondMoment_eq hP
  have han_eq : an = (1 - β) / 2 := negSecondMoment_eq hP
  have han_1ma : an = 1 - a := by linarith only [posSecondMoment_add_negSecondMoment hP]
  have hρ_nn : 0 ≤ ρ := thirdAbsoluteMoment_nonneg P
  have hρ_sq_hi : ρ ^ 2 ≤ rhoHi.toReal ^ 2 := pow_le_pow_left₀ hρ_nn hρ_hi 2
  have honeI := mem_one_nat
  have hpL_I := DInterval.mem_ofURat hpL_v
  have hpU_I := DInterval.mem_ofURat hpU_v
  have hqU_I := DInterval.mem_sub honeI hpL_I
  have hrHi_I := DInterval.mem_ofURat hrHi_v
  have hrl_I := DInterval.mem_ofURat hrl_v
  have ha0_I := DInterval.mem_ofURat ha0_v
  have hbl_I := DInterval.mem_ofSRat hbl_v
  have hbu_I := DInterval.mem_ofSRat hbu_v
  have hgl_I := DInterval.mem_ofSRat hgl_v
  have hgu_I := DInterval.mem_ofSRat hgu_v
  have hml_I := DInterval.mem_ofURat hml_v
  have hmu_I := DInterval.mem_ofURat hmu_v
  have hbp_I := DInterval.mem_ofURat hbp_v
  have hbn_I := DInterval.mem_ofURat hbn_v
  have hpU_le1 : pU.toReal ≤ 1 := pU_le_one_of_leVal hpU_v hpU1
  have hpL_le1 : pL.toReal ≤ 1 :=
    (URat.toReal_le_of_leVal hpL_v hpU_v hpLU).trans hpU_le1
  have hcs_pos : (a ^ 2 + (1 - a) ^ 2) ^ 2 ≤ (pU.toReal * a) * ρ ^ 2 :=
    hP.signwise_cs_pos_of_prob_le hp.2
  have hcs_neg : (a ^ 2 + (1 - a) ^ 2) ^ 2 ≤ ((1 - pL.toReal) * (1 - a)) * ρ ^ 2 :=
    hP.signwise_cs_neg_of_prob_ge hp.1
  have hm_pos : 0 < m := hP.halfAbsMean_pos
  have hp_real_hi : (P : Measure ℝ).real (Ioi 0) ≤ pU.toReal := by
    rw [← probMeasure_coe_eq_measureReal_band P (Ioi 0)]
    exact hp.2
  have hp_real_lo : pL.toReal ≤ (P : Measure ℝ).real (Ioi 0) := by
    rw [← probMeasure_coe_eq_measureReal_band P (Ioi 0)]
    exact hp.1
  have hq_real_hi : (P : Measure ℝ).real (Iio 0) ≤ 1 - pL.toReal := by
    have hmono : (P : Measure ℝ).real (Iio 0) ≤ (P : Measure ℝ).real (Ioi 0)ᶜ :=
      measureReal_mono fun _ hx => not_lt.mpr (le_of_lt hx)
    have hcompl : (P : Measure ℝ).real (Ioi 0)ᶜ = 1 - (P : Measure ℝ).real (Ioi 0) := by
      rw [measureReal_compl measurableSet_Ioi, probReal_univ]
    linarith only [hmono, hcompl, hp_real_lo]
  -- 1. `ρ ∈ [box.rl, box.ru]`:
  have hρ_ru : ρ ≤ box.ru.toReal :=
    hρ_hi.trans (URat.toReal_le_of_leVal hrHi_v hru_v hru_ge)
  have hρ_rl : box.rl.toReal ≤ ρ := by
    simp only [Bool.or_eq_true] at hrhoLo
    rcases hrhoLo with (hmin | hsos_pos) | hsos_neg
    · exact (URat.toReal_le_of_leVal hrl_v hrMin_v hmin).trans hρ_lo
    · have hgt := checkQuarticRhoSOS_sound hpU_I hrl_I ha0_I hsos_pos (x := a)
      have hpU_pos : 0 < pU.toReal := by
        have hm2 : m ^ 2 ≤ pU.toReal * a :=
          hP.halfAbsMean_sq_le_pos_prob_mul_second.trans
            (mul_le_mul_of_nonneg_right hp_real_hi ha_pos.le)
        nlinarith only [hm_pos, hm2, ha_pos]
      have hlt_sq : box.rl.toReal ^ 2 < ρ ^ 2 := by
        have hmul : (pU.toReal * a) * box.rl.toReal ^ 2 < (pU.toReal * a) * ρ ^ 2 := by
          linarith only [hgt, hcs_pos, show pU.toReal * box.rl.toReal ^ 2 * a =
            (pU.toReal * a) * box.rl.toReal ^ 2 by ring]
        exact lt_of_mul_lt_mul_left hmul (by positivity)
      nlinarith only [hlt_sq, hρ_nn, box.rl.toReal_nonneg]
    · have hgt := checkQuarticRhoSOS_sound hqU_I hrl_I ha0_I hsos_neg (x := 1 - a)
      have hsym : ((1 - a) ^ 2 + (1 - (1 - a)) ^ 2) ^ 2 = (a ^ 2 + (1 - a) ^ 2) ^ 2 := by ring
      rw [hsym] at hgt
      have hq_pos : 0 < 1 - pL.toReal := by
        have hm2 : m ^ 2 ≤ (1 - pL.toReal) * an :=
          hP.halfAbsMean_sq_le_neg_prob_mul_second.trans
            (mul_le_mul_of_nonneg_right hq_real_hi han_pos.le)
        nlinarith only [hm_pos, hm2, han_pos]
      have han_pos' : 0 < 1 - a := by linarith only [han_pos, han_1ma]
      have hlt_sq : box.rl.toReal ^ 2 < ρ ^ 2 := by
        have hmul :
            ((1 - pL.toReal) * (1 - a)) * box.rl.toReal ^ 2 <
              ((1 - pL.toReal) * (1 - a)) * ρ ^ 2 := by
          linarith only [hgt, hcs_neg, show (1 - pL.toReal) * box.rl.toReal ^ 2 * (1 - a) =
            ((1 - pL.toReal) * (1 - a)) * box.rl.toReal ^ 2 by ring]
        exact lt_of_mul_lt_mul_left hmul (by positivity)
      nlinarith only [hlt_sq, hρ_nn, box.rl.toReal_nonneg]
  -- 2. `β ∈ [box.bl, box.bu]`:
  have hquart_eq : (a ^ 2 + (1 - a) ^ 2) ^ 2 = (1 + β ^ 2) ^ 2 / 4 := by
    rw [ha_eq]; ring
  have hβ_bl : box.bl.toReal ≤ β := by
    set b0 := box.bl.toReal
    set Cpos := (2 : ℝ) * (pU.toReal * rhoHi.toReal ^ 2)
    have hCpos_I := DInterval.mem_mulNat 2 (DInterval.mem_mul hpU_I (DInterval.mem_sq hrHi_I))
    have hGpos_I := DInterval.mem_sub
      (DInterval.mem_sq (DInterval.mem_add honeI (DInterval.mem_sq hbl_I)))
      (DInterval.mem_mul hCpos_I (DInterval.mem_add honeI hbl_I))
    have hDpos_I := DInterval.mem_mulNat 4
      (DInterval.mem_mul hbl_I (DInterval.mem_add honeI (DInterval.mem_sq hbl_I)))
    have hG0_pos : 0 < (1 + b0 ^ 2) ^ 2 - Cpos * (1 + b0) := by
      have hlt := (SInt.blt_iff_toReal_lt _ _).mp hbetaLo.1
      rw [SInt.toReal_zero] at hlt
      push_cast at hGpos_I
      linarith only [hlt, hGpos_I.1]
    have hD0_le : 4 * (b0 * (1 + b0 ^ 2)) ≤ Cpos := by
      have hle := (SInt.ble_iff_toReal_le _ _).mp hbetaLo.2
      push_cast at hDpos_I hCpos_I
      linarith only [hle, hDpos_I.2, hCpos_I.1]
    have hG_β_le : (1 + β ^ 2) ^ 2 - Cpos * (1 + β) ≤ 0 := by
      have hpU_nn : 0 ≤ pU.toReal := pU.toReal_nonneg
      have h1 : (pU.toReal * a) * ρ ^ 2 ≤ (pU.toReal * a) * rhoHi.toReal ^ 2 :=
        mul_le_mul_of_nonneg_left hρ_sq_hi (by positivity)
      have h2 := hcs_pos.trans h1
      rw [hquart_eq, ha_eq] at h2
      dsimp [Cpos]
      linarith only [h2]
    by_contra hlt_not
    set t := b0 - β
    have ht_pos : 0 < t := by dsimp [t]; linarith only [not_le.mp hlt_not]
    have hid :
        (1 + β ^ 2) ^ 2 - Cpos * (1 + β) =
          ((1 + b0 ^ 2) ^ 2 - Cpos * (1 + b0)) +
          (Cpos - 4 * (b0 * (1 + b0 ^ 2))) * t +
          (t ^ 2 - 2 * b0 * t) ^ 2 + (2 * b0 ^ 2 + 2) * t ^ 2 := by
      have hβ_eq : β = b0 - t := by dsimp [t]; ring
      rw [hβ_eq]; ring
    have h1 : 0 ≤ (Cpos - 4 * (b0 * (1 + b0 ^ 2))) * t :=
      mul_nonneg (by linarith only [hD0_le]) ht_pos.le
    have h2 : 0 ≤ (t ^ 2 - 2 * b0 * t) ^ 2 + (2 * b0 ^ 2 + 2) * t ^ 2 := by positivity
    linarith only [hG_β_le, hid, hG0_pos, h1, h2]
  have hβ_bu : β ≤ box.bu.toReal := by
    set b1 := box.bu.toReal
    set Cneg := (2 : ℝ) * ((1 - pL.toReal) * rhoHi.toReal ^ 2)
    have hCneg_I := DInterval.mem_mulNat 2 (DInterval.mem_mul hqU_I (DInterval.mem_sq hrHi_I))
    have hGneg_I := DInterval.mem_sub
      (DInterval.mem_sq (DInterval.mem_add honeI (DInterval.mem_sq hbu_I)))
      (DInterval.mem_mul hCneg_I (DInterval.mem_sub honeI hbu_I))
    have hDneg_I := DInterval.mem_neg (DInterval.mem_mulNat 4
      (DInterval.mem_mul hbu_I (DInterval.mem_add honeI (DInterval.mem_sq hbu_I))))
    have hG1_pos : 0 < (1 + b1 ^ 2) ^ 2 - Cneg * (1 - b1) := by
      have hlt := (SInt.blt_iff_toReal_lt _ _).mp hbetaHi.1
      rw [SInt.toReal_zero] at hlt
      push_cast at hGneg_I
      linarith only [hlt, hGneg_I.1]
    have hD1_le : -(4 * (b1 * (1 + b1 ^ 2))) ≤ Cneg := by
      have hle := (SInt.ble_iff_toReal_le _ _).mp hbetaHi.2
      push_cast at hDneg_I hCneg_I
      linarith only [hle, hDneg_I.2, hCneg_I.1]
    have hG_β_le : (1 + β ^ 2) ^ 2 - Cneg * (1 - β) ≤ 0 := by
      have hq_nn : 0 ≤ 1 - pL.toReal := by linarith only [hpL_le1]
      have han_pos' : 0 < 1 - a := by linarith only [han_pos, han_1ma]
      have h1 : ((1 - pL.toReal) * (1 - a)) * ρ ^ 2 ≤
          ((1 - pL.toReal) * (1 - a)) * rhoHi.toReal ^ 2 :=
        mul_le_mul_of_nonneg_left hρ_sq_hi (by positivity)
      have h2 := hcs_neg.trans h1
      have ha' : 1 - a = (1 - β) / 2 := by linarith only [ha_eq]
      rw [hquart_eq, ha'] at h2
      dsimp [Cneg]
      linarith only [h2]
    by_contra hgt_not
    set t := β - b1
    have ht_pos : 0 < t := by dsimp [t]; linarith only [not_le.mp hgt_not]
    have hid :
        (1 + β ^ 2) ^ 2 - Cneg * (1 - β) =
          ((1 + b1 ^ 2) ^ 2 - Cneg * (1 - b1)) +
          (Cneg + 4 * (b1 * (1 + b1 ^ 2))) * t +
          (t ^ 2 + 2 * b1 * t) ^ 2 + (2 * b1 ^ 2 + 2) * t ^ 2 := by
      have hβ_eq : β = b1 + t := by dsimp [t]; ring
      rw [hβ_eq]; ring
    have h1 : 0 ≤ (Cneg + 4 * (b1 * (1 + b1 ^ 2))) * t :=
      mul_nonneg (by linarith only [hD1_le]) ht_pos.le
    have h2 : 0 ≤ (t ^ 2 + 2 * b1 * t) ^ 2 + (2 * b1 ^ 2 + 2) * t ^ 2 := by positivity
    linarith only [hG_β_le, hid, hG1_pos, h1, h2]
  -- 3. `m ∈ [box.ml, box.mu]`:
  have hm_ml : box.ml.toReal ≤ m := by
    set bminS := SInt.maxZero (SInt.max (DInterval.ofSRat box.bl).lo
      (SInt.negate (DInterval.ofSRat box.bu).hi))
    have hbmin_nn : 0 ≤ bminS.toReal := by
      dsimp [bminS]; rw [SInt.toReal_maxZero]; exact le_max_left 0 _
    have hbmin_le_abs : bminS.toReal ≤ |β| := by
      dsimp [bminS]
      rw [SInt.toReal_maxZero, SInt.toReal_max, SInt.toReal_negate]
      refine max_le (abs_nonneg β) (max_le ?_ ?_)
      · exact (hbl_I.1.trans hβ_bl).trans (le_abs_self β)
      · exact (by linarith only [hβ_bu, hbu_I.2] : -(DInterval.ofSRat box.bu).hi.toReal ≤ -β).trans
          (neg_le_abs β)
    have hbmin_sq : bminS.toReal ^ 2 ≤ β ^ 2 := by
      have := pow_le_pow_left₀ hbmin_nn hbmin_le_abs 2
      rwa [sq_abs] at this
    have hm_rho : 1 + β ^ 2 ≤ 2 * m * ρ := by
      have h1 : a ^ 2 ≤ m * bp := hP.posSecondMoment_sq_le
      have h2 : an ^ 2 ≤ m * bn := hP.negSecondMoment_sq_le
      rw [ha_eq] at h1; rw [han_eq] at h2
      have hsum : bp + bn = ρ := posThirdMoment_add_negThirdMoment hP
      have hsum_m : m * bp + m * bn = m * ρ := by rw [← mul_add, hsum]
      have hsq_b : ((1 + β) / 2) ^ 2 + ((1 - β) / 2) ^ 2 = (1 + β ^ 2) / 2 := by ring
      linarith only [h1, h2, hsum_m, hsq_b]
    have hrHi_pos : 0 < rhoHi.toReal := lt_of_lt_of_le hP.thirdAbsoluteMoment_pos hρ_hi
    have h1b_I := DInterval.mem_add honeI (DInterval.mem_sq (⟨le_rfl, le_rfl⟩ :
      (⟨bminS, bminS⟩ : DInterval).mem bminS.toReal))
    have h2rm_I := DInterval.mem_mulNat 2 (DInterval.mem_mul hrHi_I hml_I)
    have hle_b := (SInt.ble_iff_toReal_le _ _).mp hmLo
    push_cast at h2rm_I
    have hmr_le : 2 * m * ρ ≤ 2 * (rhoHi.toReal * m) := by
      have h0 : m * ρ ≤ m * rhoHi.toReal := mul_le_mul_of_nonneg_left hρ_hi hm_pos.le
      linarith only [h0, show m * rhoHi.toReal = rhoHi.toReal * m by ring]
    have h2m_le : (2 * rhoHi.toReal) * box.ml.toReal ≤ (2 * rhoHi.toReal) * m := by
      linarith only [hle_b, h2rm_I.2, h1b_I.1, hbmin_sq, hm_rho, hmr_le,
        show 2 * (rhoHi.toReal * box.ml.toReal) = (2 * rhoHi.toReal) * box.ml.toReal by ring,
        show 2 * (rhoHi.toReal * m) = (2 * rhoHi.toReal) * m by ring]
    exact le_of_mul_le_mul_left h2m_le (by positivity)
  have hm_mu : m ≤ box.mu.toReal := by
    have hm2_var := hP.halfAbsMean_sq_le_prob_mul_compl
    set p := (P (Ioi (0 : ℝ)) : ℝ)
    have hmu2_I := DInterval.mem_sq hmu_I
    simp only [Bool.or_eq_true, Bool.and_eq_true] at hmHi
    have hm2_le : m ^ 2 ≤ box.mu.toReal ^ 2 := by
      rcases hmHi with (hqtr | ⟨hpU_half, hpU_b⟩) | ⟨hpL_half, hpL_b⟩
      · have hqtr_I := mem_qtr_urat
        have hp_qtr : p * (1 - p) ≤ 1 / 4 := by
          have hsq : 0 ≤ (p - 1 / 2) ^ 2 := sq_nonneg _
          linarith only [hsq, show 1 / 4 - p * (1 - p) = (p - 1 / 2) ^ 2 by ring]
        have hle := (SInt.ble_iff_toReal_le _ _).mp hqtr
        linarith only [hm2_var, hp_qtr, hle, hqtr_I.2, hmu2_I.1]
      · have hpU_le_half : pU.toReal ≤ 1 / 2 := pU_le_half_of_leVal hpU_v hpU_half
        have hp_le_v : p * (1 - p) ≤ pU.toReal * (1 - pU.toReal) := by
          have hid : pU.toReal * (1 - pU.toReal) - p * (1 - p) =
              (pU.toReal - p) * (1 - p - pU.toReal) := by ring
          have hnn := mul_nonneg (by linarith only [hp.2] : 0 ≤ pU.toReal - p)
            (by linarith only [hp.2, hpU_le_half] : 0 ≤ 1 - p - pU.toReal)
          linarith only [hid, hnn]
        have hv_I := DInterval.mem_mul hpU_I (DInterval.mem_sub honeI hpU_I)
        have hle := (SInt.ble_iff_toReal_le _ _).mp hpU_b
        linarith only [hm2_var, hp_le_v, hle, hv_I.2, hmu2_I.1]
      · have hpL_ge_half : 1 / 2 ≤ pL.toReal := half_le_pL_of_leVal hpL_v hpL_half
        have hp_le_v : p * (1 - p) ≤ pL.toReal * (1 - pL.toReal) := by
          have hid : pL.toReal * (1 - pL.toReal) - p * (1 - p) =
              (p - pL.toReal) * (p + pL.toReal - 1) := by ring
          have hnn := mul_nonneg (by linarith only [hp.1] : 0 ≤ p - pL.toReal)
            (by linarith only [hp.1, hpL_ge_half] : 0 ≤ p + pL.toReal - 1)
          linarith only [hid, hnn]
        have hv_I := DInterval.mem_mul hpL_I hqU_I
        have hle := (SInt.ble_iff_toReal_le _ _).mp hpL_b
        linarith only [hm2_var, hp_le_v, hle, hv_I.2, hmu2_I.1]
    nlinarith only [hm2_le, hm_pos, box.mu.toReal_nonneg]
  -- 4. `γ ∈ [box.gl, box.gu]`:
  have hbp_ge : bpLo.toReal ≤ bp := by
    have hm2_pos : m ^ 2 ≤ pU.toReal * a :=
      hP.halfAbsMean_sq_le_pos_prob_mul_second.trans
        (mul_le_mul_of_nonneg_right hp_real_hi ha_pos.le)
    have ha4 : a ^ 4 ≤ m ^ 2 * bp ^ 2 := by
      have hp2 := pow_le_pow_left₀ (sq_nonneg a) hP.posSecondMoment_sq_le 2
      change (a ^ 2) ^ 2 ≤ (m * bp) ^ 2 at hp2
      linarith only [hp2, show (a ^ 2) ^ 2 = a ^ 4 by ring, show (m * bp) ^ 2 = m ^ 2 * bp ^ 2 by ring]
    have ha3 : a ^ 3 ≤ pU.toReal * bp ^ 2 := by
      have hm_mul := mul_le_mul_of_nonneg_right hm2_pos (sq_nonneg bp)
      have h1 : a * a ^ 3 = a ^ 4 := by ring
      have h2 : a * (pU.toReal * bp ^ 2) = (pU.toReal * a) * bp ^ 2 := by ring
      exact le_of_mul_le_mul_left (by linarith only [ha4, hm_mul, h1, h2]) ha_pos
    have haL_I := DInterval.mem_divNat (DInterval.mem_add honeI hbl_I) (by decide : 1 ≤ 2)
    have haL_le : (1 + box.bl.toReal) / ((2 : Nat) : ℝ) ≤ a := by
      push_cast; linarith only [ha_eq, hβ_bl]
    have haL_nn : 0 ≤ (1 + box.bl.toReal) / ((2 : Nat) : ℝ) := by
      have h0 := (SInt.ble_iff_toReal_le _ _).mp hbpOk.1
      rw [SInt.toReal_zero] at h0
      exact h0.trans haL_I.1
    have haL3_le : ((1 + box.bl.toReal) / ((2 : Nat) : ℝ)) ^ 3 ≤ a ^ 3 :=
      pow_le_pow_left₀ haL_nn haL_le 3
    have hbp_lhs := DInterval.mem_mul hpU_I (DInterval.mem_sq hbp_I)
    have haL3_I := DInterval.mem_pow haL_I 3
    have hle := (SInt.ble_iff_toReal_le _ _).mp hbpOk.2
    have hpU_pos : 0 < pU.toReal := by nlinarith only [hm_pos, hm2_pos, ha_pos]
    have hbp_sq : bpLo.toReal ^ 2 ≤ bp ^ 2 :=
      le_of_mul_le_mul_left (by linarith only [hle, hbp_lhs.2, haL3_I.1, haL3_le, ha3]) hpU_pos
    nlinarith only [hbp_sq, bpLo.toReal_nonneg, hbp_pos]
  have hbn_ge : bnLo.toReal ≤ bn := by
    have hm2_neg : m ^ 2 ≤ (1 - pL.toReal) * an :=
      hP.halfAbsMean_sq_le_neg_prob_mul_second.trans
        (mul_le_mul_of_nonneg_right hq_real_hi han_pos.le)
    have han4 : an ^ 4 ≤ m ^ 2 * bn ^ 2 := by
      have hp2 := pow_le_pow_left₀ (sq_nonneg an) hP.negSecondMoment_sq_le 2
      change (an ^ 2) ^ 2 ≤ (m * bn) ^ 2 at hp2
      linarith only [hp2, show (an ^ 2) ^ 2 = an ^ 4 by ring, show (m * bn) ^ 2 = m ^ 2 * bn ^ 2 by ring]
    have han3 : an ^ 3 ≤ (1 - pL.toReal) * bn ^ 2 := by
      have hm_mul := mul_le_mul_of_nonneg_right hm2_neg (sq_nonneg bn)
      have h1 : an * an ^ 3 = an ^ 4 := by ring
      have h2 : an * ((1 - pL.toReal) * bn ^ 2) = ((1 - pL.toReal) * an) * bn ^ 2 := by ring
      exact le_of_mul_le_mul_left (by linarith only [han4, hm_mul, h1, h2]) han_pos
    have hanL_I := DInterval.mem_divNat (DInterval.mem_sub honeI hbu_I) (by decide : 1 ≤ 2)
    have hanL_le : (1 - box.bu.toReal) / ((2 : Nat) : ℝ) ≤ an := by
      push_cast; linarith only [han_eq, hβ_bu]
    have hanL_nn : 0 ≤ (1 - box.bu.toReal) / ((2 : Nat) : ℝ) := by
      have h0 := (SInt.ble_iff_toReal_le _ _).mp hbnOk.1
      rw [SInt.toReal_zero] at h0
      exact h0.trans hanL_I.1
    have hanL3_le : ((1 - box.bu.toReal) / ((2 : Nat) : ℝ)) ^ 3 ≤ an ^ 3 :=
      pow_le_pow_left₀ hanL_nn hanL_le 3
    have hbn_lhs := DInterval.mem_mul hqU_I (DInterval.mem_sq hbn_I)
    have hanL3_I := DInterval.mem_pow hanL_I 3
    have hle := (SInt.ble_iff_toReal_le _ _).mp hbnOk.2
    have hq_pos : 0 < 1 - pL.toReal := by nlinarith only [hm_pos, hm2_neg, han_pos]
    have hbn_sq : bnLo.toReal ^ 2 ≤ bn ^ 2 :=
      le_of_mul_le_mul_left (by linarith only [hle, hbn_lhs.2, hanL3_I.1, hanL3_le, han3]) hq_pos
    nlinarith only [hbn_sq, bnLo.toReal_nonneg, hbn_pos]
  have hsum3 : bp + bn = ρ := posThirdMoment_add_negThirdMoment hP
  have hsub3 : bp - bn = γ := posThirdMoment_sub_negThirdMoment hP
  have hγ_gl : box.gl.toReal ≤ γ := by
    simp only [Bool.or_eq_true] at hgLo
    rcases hgLo with hg1 | hg2
    · have hnI := DInterval.mem_neg hrHi_I
      have hle := (SInt.ble_iff_toReal_le _ _).mp hg1
      linarith only [hle, hgl_I.2, hnI.1, hbp_pos, hsum3, hsub3, hρ_hi]
    · have hdI := DInterval.mem_sub (DInterval.mem_mulNat 2 hbp_I) hrHi_I
      have hle := (SInt.ble_iff_toReal_le _ _).mp hg2
      push_cast at hdI
      linarith only [hle, hgl_I.2, hdI.1, hbp_ge, hsum3, hsub3, hρ_hi]
  have hγ_gu : γ ≤ box.gu.toReal := by
    simp only [Bool.or_eq_true] at hgHi
    rcases hgHi with hg1 | hg2
    · have hle := (SInt.ble_iff_toReal_le _ _).mp hg1
      linarith only [hle, hgu_I.1, hrHi_I.2, hbn_pos, hsum3, hsub3, hρ_hi]
    · have hdI := DInterval.mem_sub hrHi_I (DInterval.mem_mulNat 2 hbn_I)
      have hle := (SInt.ble_iff_toReal_le _ _).mp hg2
      push_cast at hdI
      linarith only [hle, hgu_I.1, hdI.2, hbn_ge, hsum3, hsub3, hρ_hi]
  exact ⟨hbox_v, ⟨hρ_rl, hρ_ru⟩, ⟨hβ_bl, hβ_bu⟩, ⟨hγ_gl, hγ_gu⟩, ⟨hm_ml, hm_mu⟩⟩

end IrreducibleRootBox

/-- Corrupted root-box negative control: claiming `β ≥ 1 / 2` on `p ∈ [2 / 5, 41 / 100]` in `B0`
is rejected by `checkMomentRootBox`. -/
theorem checkMomentRootBox_rejects_corrupted :
    checkMomentRootBox ⟨2, 5⟩ ⟨41, 100⟩ ⟨1, 1⟩ ⟨11, 10⟩ ⟨3, 5⟩ ⟨0, 1⟩ ⟨0, 1⟩
      ⟨⟨1, 1⟩, ⟨11, 10⟩, ⟨false, 1, 2⟩, ⟨false, 3, 4⟩,
       ⟨true, 11, 10⟩, ⟨false, 11, 10⟩, ⟨1, 5⟩, ⟨1, 2⟩⟩ = false := by
  prawitz_kernel_eq_rfl

end BerryEsseen
