module

public import BerryEsseen.Certificates.CompactCount10To11Defs
public import BerryEsseen.Certificates.FiniteCountFastCerts

/-!
# Soundness of `CompactCount10To11` (`CompactCount10To11Certs`)

Establishes full real soundness for the extended compact count-forest verifier
`checkSlimCountForest1011Fast` across all sample sizes `n ≥ 2` (in particular `n = 10` and `n = 11`):

1. **`checkJointInwardEmptyDI_sound`:** proves `False` from `checkJointInwardEmptyDI spec b = true`
   under `FiniteCountHyp spec P H` and `b.mem` via `common_inward_rho_lower_bound` and the exact
   quadratic Taylor majorant `(x^2 + s)^{3/2} ≤ x^3 + (3/2) x s + (3/8) s^2 / x`.
2. **`evalRhoVarFloorDI_sound`:** proves that `evalRhoVarFloorDI spec b` either refutes `b.mem`
   (`isEmpty = true → False`) or tightens `b.lamL` soundly (`lamLNew.toReal ≤ n * signNoiseBudget P`).
3. **`checkSlimCountForest1011Fast_sound` & `checkSlimCountForest1011Fast_lt_esseenConstant`:**
   combines both leaf filters with `checkSlimLeafDI_sound` and `finite_rootBox_witness` to deduce
   `√n / ρ(P) * (rawSumCDF P n H - Φ(H / √n)) ≤ spec.scoreCap.toReal` (`< esseenConstant`),
   together with formal corrupted-witness negative controls.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal ENNReal

namespace BerryEsseen.CompactCount10To11

open BerryEsseen.FiniteCountFast

private theorem pt1011_mem (s : SInt) : (⟨s, s⟩ : DInterval).mem s.toReal := ⟨le_rfl, le_rfl⟩

private theorem nat_mul_def1011 (a b : Nat) : Nat.mul a b = a * b := rfl
private theorem nat_add_def1011 (a b : Nat) : Nat.add a b = a + b := rfl
private theorem nat_sub_def1011 (a b : Nat) : Nat.sub a b = a - b := rfl
private theorem nat_div_def1011 (a b : Nat) : Nat.div a b = a / b := rfl

private theorem forceURat_eq1011 {α : Type} (q : URat) (f : URat → α) :
    forceURat q f = f q := by
  rcases q with ⟨nm, dn⟩
  simp [forceURat]

private theorem sint_min_neg_false1011 {a b : SInt} (ha : a.neg = false) (hb : b.neg = false) :
    (SInt.min a b).neg = false := by
  unfold SInt.min; split_ifs <;> assumption

private theorem sint_max_neg_false1011 {a b : SInt} (ha : a.neg = false) (hb : b.neg = false) :
    (SInt.max a b).neg = false := by
  unfold SInt.max; split_ifs <;> assumption

private theorem qtrDI_exact1011 :
    (DInterval.ofURat ⟨1, 4⟩).lo.toReal = 1 / 4 ∧
    (DInterval.ofURat ⟨1, 4⟩).hi.toReal = 1 / 4 := by
  unfold DInterval.ofURat SInt.toReal SInt.toInt prawitzGridScale
  simp only [nat_mul_def1011, nat_add_def1011, nat_sub_def1011, nat_div_def1011]
  norm_num

private theorem urat_leVal_iff_toReal_le1011 {a b : URat}
    (ha : a.valid = true) (hb : b.valid = true) :
    URat.leVal a b = true ↔ a.toReal ≤ b.toReal := by
  constructor
  · exact URat.toReal_le_of_leVal ha hb
  · intro hle
    have ha_d : (0 : ℝ) < (a.den : ℝ) := a.den_pos_of_valid ha
    have hb_d : (0 : ℝ) < (b.den : ℝ) := b.den_pos_of_valid hb
    have hmul_r : (a.num : ℝ) * (b.den : ℝ) ≤ (b.num : ℝ) * (a.den : ℝ) :=
      (div_le_div_iff₀ ha_d hb_d).mp hle
    have hmul_n : a.num * b.den ≤ b.num * a.den := by exact_mod_cast hmul_r
    unfold URat.leVal
    simp only [nat_mul_def1011]
    exact Nat.ble_eq_true_of_le hmul_n

private theorem variance_bounds1011_sound {pL pU : URat}
    (hpLv : pL.valid = true) (hpUv : pU.valid = true)
    (hpLU : pL.toReal ≤ pU.toReal) (hpU99 : pU.toReal ≤ 99 / 100) :
    let one := DInterval.ofNat 1
    let qtr := DInterval.ofURat ⟨1, 4⟩
    let plI := DInterval.ofURat pL
    let puI := DInterval.ofURat pU
    let vLeft := DInterval.mul plI (DInterval.sub one plI)
    let vRight := DInterval.mul puI (DInterval.sub one puI)
    let vlI : DInterval := ⟨SInt.min vLeft.lo vRight.lo, SInt.min vLeft.hi vRight.hi⟩
    let vhI : DInterval :=
      if URat.leVal pL ⟨1, 2⟩ && URat.leVal ⟨1, 2⟩ pU then qtr
      else ⟨SInt.min qtr.hi (SInt.max vLeft.lo vRight.lo),
            SInt.min qtr.hi (SInt.max vLeft.hi vRight.hi)⟩
    let vL : ℝ := min (pL.toReal * (1 - pL.toReal)) (pU.toReal * (1 - pU.toReal))
    let vU : ℝ :=
      if pL.toReal ≤ 1 / 2 ∧ 1 / 2 ≤ pU.toReal then 1 / 4
      else max (pL.toReal * (1 - pL.toReal)) (pU.toReal * (1 - pU.toReal))
    NonnegDI vlI ∧ NonnegDI vhI ∧
    vlI.mem vL ∧ vhI.mem vU ∧
    vhI.hi.toReal ≤ 1 / 4 ∧
    (∀ x ∈ Icc pL.toReal pU.toReal, vL ≤ x * (1 - x) ∧ x * (1 - x) ≤ vU) := by
  dsimp only
  set one := DInterval.ofNat 1
  set qtr := DInterval.ofURat ⟨1, 4⟩
  set plI := DInterval.ofURat pL
  set puI := DInterval.ofURat pU
  set vLeft := DInterval.mul plI (DInterval.sub one plI)
  set vRight := DInterval.mul puI (DInterval.sub one puI)
  set vlI : DInterval := ⟨SInt.min vLeft.lo vRight.lo, SInt.min vLeft.hi vRight.hi⟩
  set vL : ℝ := min (pL.toReal * (1 - pL.toReal)) (pU.toReal * (1 - pU.toReal))
  have hvL_m : vLeft.mem (pL.toReal * (1 - pL.toReal)) :=
    DInterval.mem_mul (DInterval.mem_ofURat hpLv)
      (by simpa [one] using DInterval.mem_sub (DInterval.mem_ofNat 1) (DInterval.mem_ofURat hpLv))
  have hvR_m : vRight.mem (pU.toReal * (1 - pU.toReal)) :=
    DInterval.mem_mul (DInterval.mem_ofURat hpUv)
      (by simpa [one] using DInterval.mem_sub (DInterval.mem_ofNat 1) (DInterval.mem_ofURat hpUv))
  have hvL_nn : NonnegDI vLeft := nonnegDI_mul (nonnegDI_ofURat pL)
    (nonnegDI_one_sub_ofURat_99_100 hpLv (hpLU.trans hpU99))
  have hvR_nn : NonnegDI vRight := nonnegDI_mul (nonnegDI_ofURat pU)
    (nonnegDI_one_sub_ofURat_99_100 hpUv hpU99)
  have hqtr_nn : NonnegDI qtr := nonnegDI_ofURat ⟨1, 4⟩
  have hvl_nn : NonnegDI vlI :=
    ⟨sint_min_neg_false1011 hvL_nn.1 hvR_nn.1, sint_min_neg_false1011 hvL_nn.2 hvR_nn.2⟩
  have hvlI_m : vlI.mem vL := by
    refine ⟨?_, ?_⟩
    · dsimp [vlI, vL]; rw [SInt.toReal_min]; exact min_le_min hvL_m.1 hvR_m.1
    · dsimp [vlI, vL]; rw [SInt.toReal_min]; exact min_le_min hvL_m.2 hvR_m.2
  have hhalf_eq : (⟨1, 2⟩ : URat).toReal = 1 / 2 := by unfold URat.toReal; norm_num
  have hstrad_iff :
      (URat.leVal pL ⟨1, 2⟩ && URat.leVal ⟨1, 2⟩ pU) = true ↔
        (pL.toReal ≤ 1 / 2 ∧ 1 / 2 ≤ pU.toReal) := by
    rw [Bool.and_eq_true, urat_leVal_iff_toReal_le1011 hpLv rfl,
        urat_leVal_iff_toReal_le1011 rfl hpUv, hhalf_eq]
  have hpq_quarter : ∀ t : ℝ, t * (1 - t) ≤ 1 / 4 := fun t => by
    nlinarith [sq_nonneg (t - 1 / 2)]
  refine ⟨hvl_nn, ?_, hvlI_m, ?_, ?_, ?_⟩
  · split_ifs
    · exact hqtr_nn
    · exact ⟨sint_min_neg_false1011 hqtr_nn.2 (sint_max_neg_false1011 hvL_nn.1 hvR_nn.1),
             sint_min_neg_false1011 hqtr_nn.2 (sint_max_neg_false1011 hvL_nn.2 hvR_nn.2)⟩
  · by_cases hst : pL.toReal ≤ 1 / 2 ∧ 1 / 2 ≤ pU.toReal
    · have hb : (URat.leVal pL ⟨1, 2⟩ && URat.leVal ⟨1, 2⟩ pU) = true := hstrad_iff.mpr hst
      simp only [hb, hst, and_self, ↓reduceIte]
      exact ⟨qtrDI_exact1011.1.le, qtrDI_exact1011.2.ge⟩
    · have hb : (URat.leVal pL ⟨1, 2⟩ && URat.leVal ⟨1, 2⟩ pU) = false := by
        cases h : URat.leVal pL ⟨1, 2⟩ && URat.leVal ⟨1, 2⟩ pU
        · rfl
        · exact False.elim (hst (hstrad_iff.mp h))
      simp only [hb, Bool.false_eq_true, hst, ↓reduceIte]
      refine ⟨?_, ?_⟩
      · change (SInt.min qtr.hi (SInt.max vLeft.lo vRight.lo)).toReal ≤ _
        rw [SInt.toReal_min, SInt.toReal_max]
        exact (min_le_right _ _).trans (max_le_max hvL_m.1 hvR_m.1)
      · change _ ≤ (SInt.min qtr.hi (SInt.max vLeft.hi vRight.hi)).toReal
        rw [SInt.toReal_min, SInt.toReal_max, qtrDI_exact1011.2]
        exact le_min (max_le (hpq_quarter _) (hpq_quarter _)) (max_le_max hvL_m.2 hvR_m.2)
  · split_ifs
    · exact qtrDI_exact1011.2.le
    · change (SInt.min qtr.hi (SInt.max vLeft.hi vRight.hi)).toReal ≤ 1 / 4
      rw [SInt.toReal_min, qtrDI_exact1011.2]
      exact min_le_left _ _
  · intro x hx
    refine ⟨?_, ?_⟩
    · rcases le_total x (1 / 2) with hx_lo | hx_hi
      · exact (min_le_left _ _).trans (pq_mono_below_half hx.1 hx_lo)
      · have h1 : pU.toReal * (1 - pU.toReal) ≤ x * (1 - x) := by
          have hd : x * (1 - x) - pU.toReal * (1 - pU.toReal) =
              (pU.toReal - x) * (x + pU.toReal - 1) := by ring
          nlinarith [hx.2, hx_hi]
        exact (min_le_right _ _).trans h1
    · split_ifs with hst
      · exact hpq_quarter x
      · rcases lt_or_ge pU.toReal (1 / 2) with hpU_lt | hpU_ge
        · exact (pq_mono_below_half hx.2 hpU_lt.le).trans (le_max_right _ _)
        · have hpL_gt : 1 / 2 < pL.toReal := by
            by_contra hle; exact hst ⟨not_lt.mp hle, hpU_ge⟩
          have h1 : x * (1 - x) ≤ pL.toReal * (1 - pL.toReal) := by
            have hd : pL.toReal * (1 - pL.toReal) - x * (1 - x) =
                (x - pL.toReal) * (x + pL.toReal - 1) := by ring
            nlinarith [hx.1, hpL_gt]
          exact h1.trans (le_max_left _ _)

/-! ## 1. Elementary Algebraic Inequalities for `(v + s)^{3/2}` and Bilinear Corners -/

/-- Exact quadratic Taylor upper bound `(v + s)^{3/2} ≤ v^{3/2} + (3/2) √v s + (3/8 / √v) s^2`
for `v > 0` and `s ≥ 0`. -/
private theorem rpow_three_halves_le_taylor_quad {v s : ℝ} (hv : 0 < v) (hs : 0 ≤ s) :
    (v + s) ^ (3 / 2 : ℝ) ≤
      v ^ (3 / 2 : ℝ) + (3 / 2 : ℝ) * Real.sqrt v * s + (3 / 8 : ℝ) * s ^ 2 / Real.sqrt v := by
  set x := Real.sqrt v
  have hx_pos : 0 < x := Real.sqrt_pos.mpr hv
  have hx2 : x ^ 2 = v := Real.sq_sqrt hv.le
  have hvs_nn : 0 ≤ v + s := by linarith
  have hlhs_eq : (v + s) ^ (3 / 2 : ℝ) = (v + s) * Real.sqrt (v + s) :=
    rpow_three_halves_eq_mul_sqrt hvs_nn
  have hv32_eq : v ^ (3 / 2 : ℝ) = x ^ 3 := by
    rw [rpow_three_halves_eq_mul_sqrt hv.le]
    change v * x = x ^ 3
    rw [← hx2]; ring
  rw [hlhs_eq, hv32_eq]
  set rhs := x ^ 3 + (3 / 2 : ℝ) * x * s + (3 / 8 : ℝ) * s ^ 2 / x
  have hrhs_nn : 0 ≤ rhs := by dsimp [rhs]; positivity
  have hmul_rhs : x * rhs = x ^ 4 + (3 / 2 : ℝ) * x ^ 2 * s + (3 / 8 : ℝ) * s ^ 2 := by
    dsimp [rhs]; field_simp [hx_pos.ne']
  have hlhs_sq : (x * ((v + s) * Real.sqrt (v + s))) ^ 2 = x ^ 2 * (x ^ 2 + s) ^ 3 := by
    have hsq_vs : (Real.sqrt (v + s)) ^ 2 = x ^ 2 + s := by
      rw [Real.sq_sqrt hvs_nn, hx2]
    calc
      (x * ((v + s) * Real.sqrt (v + s))) ^ 2
          = x ^ 2 * (v + s) ^ 2 * (Real.sqrt (v + s)) ^ 2 := by ring
      _ = x ^ 2 * (x ^ 2 + s) ^ 3 := by rw [hsq_vs, ← hx2]; ring
  have hrhs_sq_ge : x ^ 2 * (x ^ 2 + s) ^ 3 ≤ (x * rhs) ^ 2 := by
    rw [hmul_rhs]
    have hid : (x ^ 4 + (3 / 2 : ℝ) * x ^ 2 * s + (3 / 8 : ℝ) * s ^ 2) ^ 2 -
        x ^ 2 * (x ^ 2 + s) ^ 3 = (1 / 8 : ℝ) * x ^ 2 * s ^ 3 + (9 / 64 : ℝ) * s ^ 4 := by ring
    have hnn : 0 ≤ (1 / 8 : ℝ) * x ^ 2 * s ^ 3 + (9 / 64 : ℝ) * s ^ 4 := by positivity
    linarith only [hid, hnn]
  rw [← hlhs_sq] at hrhs_sq_ge
  have h1 : x * ((v + s) * Real.sqrt (v + s)) ≤ x * rhs := by
    have hnn_l : 0 ≤ x * ((v + s) * Real.sqrt (v + s)) := by positivity
    have hnn_r : 0 ≤ x * rhs := mul_nonneg hx_pos.le hrhs_nn
    nlinarith
  exact le_of_mul_le_mul_left h1 hx_pos

/-- Exact linear Taylor lower bound `v * √v + (3/2) √v s ≤ (v + s)^{3/2}` for `v ≥ 0` and `s ≥ 0`. -/
private theorem taylor_lin_le_rpow_three_halves {v s : ℝ} (hv : 0 ≤ v) (hs : 0 ≤ s) :
    v * Real.sqrt v + (3 / 2 : ℝ) * Real.sqrt v * s ≤ (v + s) ^ (3 / 2 : ℝ) := by
  set x := Real.sqrt v
  have hx_nn : 0 ≤ x := Real.sqrt_nonneg v
  have hx2 : x ^ 2 = v := Real.sq_sqrt hv
  have hvs_nn : 0 ≤ v + s := add_nonneg hv hs
  rw [rpow_three_halves_eq_mul_sqrt hvs_nn]
  have hlhs_nn : 0 ≤ v * x + (3 / 2 : ℝ) * x * s := by positivity
  have hrhs_nn : 0 ≤ (v + s) * Real.sqrt (v + s) := by positivity
  have hlhs_sq : (v * x + (3 / 2 : ℝ) * x * s) ^ 2 = (x ^ 3 + (3 / 2 : ℝ) * x * s) ^ 2 := by
    rw [← hx2]; ring
  have hrhs_sq : ((v + s) * Real.sqrt (v + s)) ^ 2 = (x ^ 2 + s) ^ 3 := by
    have hsq_vs : (Real.sqrt (v + s)) ^ 2 = x ^ 2 + s := by rw [Real.sq_sqrt hvs_nn, hx2]
    calc
      ((v + s) * Real.sqrt (v + s)) ^ 2 = (v + s) ^ 2 * (Real.sqrt (v + s)) ^ 2 := by ring
      _ = (x ^ 2 + s) ^ 3 := by rw [hsq_vs, ← hx2]; ring
  have hdiff : (x ^ 2 + s) ^ 3 - (x ^ 3 + (3 / 2 : ℝ) * x * s) ^ 2 =
      (3 / 4 : ℝ) * x ^ 2 * s ^ 2 + s ^ 3 := by ring
  have hge : (v * x + (3 / 2 : ℝ) * x * s) ^ 2 ≤ ((v + s) * Real.sqrt (v + s)) ^ 2 := by
    rw [hlhs_sq, hrhs_sq]
    have : 0 ≤ (3 / 4 : ℝ) * x ^ 2 * s ^ 2 + s ^ 3 := by positivity
    linarith only [hdiff, this]
  nlinarith

private theorem affine_ge_min_endpoints {m b xL xU x : ℝ} (hx : x ∈ Icc xL xU) :
    min (m * xL + b) (m * xU + b) ≤ m * x + b := by
  rcases le_total 0 m with hm | hm
  · exact (min_le_left _ _).trans (by nlinarith [hx.1])
  · exact (min_le_right _ _).trans (by nlinarith [hx.2])

private theorem affine_le_max_endpoints {m b xL xU x : ℝ} (hx : x ∈ Icc xL xU) :
    m * x + b ≤ max (m * xL + b) (m * xU + b) := by
  rcases le_total 0 m with hm | hm
  · exact (by nlinarith [hx.2] : m * x + b ≤ m * xU + b).trans (le_max_right _ _)
  · exact (by nlinarith [hx.1] : m * x + b ≤ m * xL + b).trans (le_max_left _ _)

private theorem joint_bstar_ge_corners {pL pU alL alU p α d : ℝ}
    (hd : 0 ≤ d) (hp : p ∈ Icc pL pU) (hα : α ∈ Icc alL alU) :
    let f := fun x a => 3 * x * (1 - a) + 3 * (1 - x) * a - d * max a (1 - a)
    min (min (f pL alL) (f pL alU)) (min (f pU alL) (f pU alU)) ≤ f p α := by
  intro f
  have hconv_α : min (f p alL) (f p alU) ≤ f p α := by
    by_cases heq : alL = alU
    · have hα_eq : α = alL := le_antisymm (hα.2.trans_eq heq.symm) hα.1
      rw [hα_eq]; exact min_le_left _ _
    · have hlt : alL < alU := lt_of_le_of_ne (hα.1.trans hα.2) heq
      set t := (α - alL) / (alU - alL)
      have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hα.1) (sub_pos.mpr hlt).le
      have ht1 : 0 ≤ 1 - t := by
        have : t ≤ 1 := (div_le_one (sub_pos.mpr hlt)).mpr (by linarith [hα.2])
        linarith
      have hα_comb : α = (1 - t) * alL + t * alU := by
        dsimp [t]; field_simp [(sub_pos.mpr hlt).ne']; ring
      have h1α_comb : 1 - α = (1 - t) * (1 - alL) + t * (1 - alU) := by rw [hα_comb]; ring
      have hmax_le : max α (1 - α) ≤ (1 - t) * max alL (1 - alL) + t * max alU (1 - alU) := by
        refine max_le ?_ ?_
        · rw [hα_comb]
          exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ht1)
            (mul_le_mul_of_nonneg_left (le_max_left _ _) ht0)
        · rw [h1α_comb]
          exact add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) ht1)
            (mul_le_mul_of_nonneg_left (le_max_right _ _) ht0)
      have hd_max : d * max α (1 - α) ≤
          (1 - t) * (d * max alL (1 - alL)) + t * (d * max alU (1 - alU)) := by
        have hm := mul_le_mul_of_nonneg_left hmax_le hd
        linarith only [hm,
          show d * ((1 - t) * max alL (1 - alL) + t * max alU (1 - alU)) =
            (1 - t) * (d * max alL (1 - alL)) + t * (d * max alU (1 - alU)) by ring]
      have hlin_comb : 3 * p * (1 - α) + 3 * (1 - p) * α =
          (1 - t) * (3 * p * (1 - alL) + 3 * (1 - p) * alL) +
          t * (3 * p * (1 - alU) + 3 * (1 - p) * alU) := by
        rw [hα_comb]; ring
      have hcomb_ge : (1 - t) * f p alL + t * f p alU ≤ f p α := by
        dsimp [f]; linarith only [hlin_comb, hd_max]
      have hmin_le : min (f p alL) (f p alU) ≤ (1 - t) * f p alL + t * f p alU := by
        have h1 := mul_le_mul_of_nonneg_left (min_le_left (f p alL) (f p alU)) ht1
        have h2 := mul_le_mul_of_nonneg_left (min_le_right (f p alL) (f p alU)) ht0
        linarith only [h1, h2,
          show (1 - t) * min (f p alL) (f p alU) + t * min (f p alL) (f p alU) =
            min (f p alL) (f p alU) by ring]
      exact hmin_le.trans hcomb_ge
  have hp_alL : min (f pL alL) (f pU alL) ≤ f p alL := by
    have h := affine_ge_min_endpoints (m := 3 - 6 * alL) (b := 3 * alL - d * max alL (1 - alL)) hp
    have e1 : f pL alL = (3 - 6 * alL) * pL + (3 * alL - d * max alL (1 - alL)) := by dsimp [f]; ring
    have e2 : f pU alL = (3 - 6 * alL) * pU + (3 * alL - d * max alL (1 - alL)) := by dsimp [f]; ring
    have e3 : f p alL = (3 - 6 * alL) * p + (3 * alL - d * max alL (1 - alL)) := by dsimp [f]; ring
    rw [e1, e2, e3]; exact h
  have hp_alU : min (f pL alU) (f pU alU) ≤ f p alU := by
    have h := affine_ge_min_endpoints (m := 3 - 6 * alU) (b := 3 * alU - d * max alU (1 - alU)) hp
    have e1 : f pL alU = (3 - 6 * alU) * pL + (3 * alU - d * max alU (1 - alU)) := by dsimp [f]; ring
    have e2 : f pU alU = (3 - 6 * alU) * pU + (3 * alU - d * max alU (1 - alU)) := by dsimp [f]; ring
    have e3 : f p alU = (3 - 6 * alU) * p + (3 * alU - d * max alU (1 - alU)) := by dsimp [f]; ring
    rw [e1, e2, e3]; exact h
  have h4 : min (min (f pL alL) (f pL alU)) (min (f pU alL) (f pU alU)) ≤
      min (f p alL) (f p alU) := by
    refine le_min ?_ ?_
    · exact (min_le_min (min_le_left _ _) (min_le_left _ _)).trans hp_alL
    · exact (min_le_min (min_le_right _ _) (min_le_right _ _)).trans hp_alU
  exact h4.trans hconv_α

private theorem evalJointBCornerLoDI_sound {pIc aIc : DInterval} {dS : SInt} {p a : ℝ}
    (hd : 0 ≤ dS.toReal) (hp : pIc.mem p) (ha : aIc.mem a) :
    (evalJointBCornerLoDI pIc aIc dS).toReal ≤
      3 * p * (1 - a) + 3 * (1 - p) * a - dS.toReal * max a (1 - a) := by
  unfold evalJointBCornerLoDI
  dsimp only
  set one := DInterval.ofNat 1
  set oneSubA := DInterval.sub one aIc
  set mHi := SInt.max aIc.hi oneSubA.hi
  have h1a : oneSubA.mem (1 - a) := by
    simpa [one] using DInterval.mem_sub (DInterval.mem_ofNat 1) ha
  have hmax_le : max a (1 - a) ≤ mHi.toReal := by
    dsimp [mHi]; rw [SInt.toReal_max]
    exact max_le_max ha.2 h1a.2
  have hlin := DInterval.mem_add
    (DInterval.mem_mul (DInterval.mem_mulNat 3 hp) h1a)
    (DInterval.mem_mul (DInterval.mem_mulNat 3
      (by simpa [one] using DInterval.mem_sub (DInterval.mem_ofNat 1) hp)) ha)
  rw [Nat.cast_ofNat] at hlin
  have hm_prod := DInterval.mem_mul (pt1011_mem dS) (pt1011_mem mHi)
  have hsub := DInterval.mem_sub hlin hm_prod
  have hd_le : dS.toReal * max a (1 - a) ≤ dS.toReal * mHi.toReal :=
    mul_le_mul_of_nonneg_left hmax_le hd
  linarith only [hsub.1, hd_le]

/-! ## 2. Soundness of `checkJointInwardEmptyDI` -/

/-- **`checkJointInwardEmptyDI` soundness:** if `checkJointInwardEmptyDI spec b = true`, then no
standardized law `(P, H)` satisfying `FiniteCountHyp spec P H` can lie in `b.mem`. -/
theorem checkJointInwardEmptyDI_sound {spec : FiniteCountSpec}
    {P : ProbabilityMeasure ℝ} {H : ℝ} (hyp : FiniteCountHyp spec P H)
    {b : Box5Shift} {α u : ℝ}
    (hα0 : (1 - (P (Ioi (0 : ℝ)) : ℝ)) * (∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P) =
      (1 - α) * Mixture.signNoiseBudget P)
    (hα1 : (P (Ioi (0 : ℝ)) : ℝ) * (∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P) =
      α * Mixture.signNoiseBudget P)
    (hb_mem : b.mem (P (Ioi (0 : ℝ)) : ℝ) ((spec.n : ℝ) * Mixture.signNoiseBudget P)
      α u (canonicalNegInward P))
    (hok : checkJointInwardEmptyDI spec b = true) :
    False := by
  have hP := hyp.std
  unfold checkJointInwardEmptyDI at hok
  dsimp only at hok
  set uL := uShiftToSRat b.uShiftL
  set uU := uShiftToSRat b.uShiftU
  set box5 : Box5 :=
    { pL := b.pL, pU := b.pU, lamL := b.lamL, lamU := b.lamU,
      alL := b.alL, alU := b.alU, uL := uL, uU := uU, a0L := b.a0L, a0U := b.a0U }
  by_cases hg0 : (spec.valid && box5.validGen &&
      URat.leVal spec.pL b.pL && URat.leVal b.pU spec.pU &&
      URat.leVal b.lamU spec.lamMax && URat.leVal b.a0U spec.d0) = true
  · simp only [hg0, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
    simp only [Bool.and_eq_true, and_assoc] at hg0
    rcases hg0 with ⟨hspec_val, hb_val, _, _, _, _⟩
    obtain ⟨hn2, _, _, _, _, _, _, _, _,
            hlamM_pos, hlamM_v, hd0_pos, hd0_v, _,
            _, _, _, hrhoHi_pos, hrhoHi_v, _,
            _, _, _, _, _, _, _, _,
            _, _, hdCap_v, hbc_v, hgc_pos, hgc_v, hhc_v,
            _, _, _, _, _, _⟩ := finite_spec_valid_props hspec_val
    obtain ⟨hpLp, hpLv, hpUv, hpLU, hpU99, hlamLv, hlamUv, _, halLv, halUv, hal0, _, halU1,
            _, _, _, _, _, _, _, _⟩ := box5_validGen_props hb_val
    rcases hb_mem with ⟨hp_box, hlam_box, hα_box, _, _⟩
    set one := DInterval.ofNat 1
    set qtr := DInterval.ofURat ⟨1, 4⟩
    set plI := DInterval.ofURat b.pL
    set puI := DInterval.ofURat b.pU
    set vLeft := DInterval.mul plI (DInterval.sub one plI)
    set vRight := DInterval.mul puI (DInterval.sub one puI)
    set vlI : DInterval := ⟨SInt.min vLeft.lo vRight.lo, SInt.min vLeft.hi vRight.hi⟩
    set vhI : DInterval :=
      if URat.leVal b.pL ⟨1, 2⟩ && URat.leVal ⟨1, 2⟩ b.pU then qtr
      else ⟨SInt.min qtr.hi (SInt.max vLeft.lo vRight.lo),
            SInt.min qtr.hi (SInt.max vLeft.hi vRight.hi)⟩
    set loI := DInterval.ofURat b.lamL
    set hiI := DInterval.ofURat b.lamU
    set sI := DInterval.divNat ⟨loI.lo, hiI.hi⟩ spec.n
    set lamMaxI := DInterval.ofURat spec.lamMax
    set d0I := DInterval.ofURat spec.d0
    set dCapI := DInterval.ofURat spec.dCap
    set bChI := DInterval.ofURat spec.bCharge
    set gChI := DInterval.ofURat spec.gCharge
    set hChI := DInterval.ofURat spec.hCharge
    set rhI := DInterval.ofURat spec.rhoHi
    by_cases hg1 : (lamMaxI.posGuard && gChI.posGuard && vlI.posGuard) = true
    · simp only [hg1, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
      simp only [Bool.and_eq_true] at hg1
      rcases hg1 with ⟨⟨hlamM_pg, hgCh_pg⟩, hvl_pg⟩
      obtain ⟨hvl_nn, _, hvlI, hvhI, hvh_q, hv_all⟩ :=
        variance_bounds1011_sound hpLv hpUv hpLU hpU99
      set p := (P (Ioi (0 : ℝ)) : ℝ)
      set s := Mixture.signNoiseBudget P
      set lam := (spec.n : ℝ) * s
      set v := p * (1 - p)
      have hs_nn : 0 ≤ s := Mixture.signNoiseBudget_nonneg P
      have hloI := DInterval.mem_ofURat hlamLv
      have hhiI := DInterval.mem_ofURat hlamUv
      have hlo_nn : 0 ≤ loI.lo.toReal := (nonnegDI_ofURat b.lamL).lo_nonneg
      have hlamI_m : (⟨loI.lo, hiI.hi⟩ : DInterval).mem lam :=
        ⟨hloI.1.trans hlam_box.1, hlam_box.2.trans hhiI.2⟩
      have hsI_m : sI.mem s := by
        have hd := DInterval.mem_divNat hlamI_m (by omega : 1 ≤ spec.n)
        have hn_ne : ((spec.n : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        simpa [sI, lam, mul_div_cancel_left₀ s hn_ne] using hd
      obtain ⟨g, hgL, hgR, hcanon, ha0_nn, ha1_nn, _, _, hB0, hB1, _, _⟩ :=
        finite_canonical_inward_props hyp
      set a0 := canonicalNegInward P
      set a1 := posNormInward P g.right
      have hbud_raw := hyp.inward_budget g hgL hgR
      rw [← hcanon] at hbud_raw
      have haff_raw := hyp.inward_affine g hgL hgR
      rw [← hcanon] at haff_raw
      set loPt : DInterval := ⟨loI.lo, loI.lo⟩
      set budHi := (DInterval.sub (DInterval.sub ⟨dCapI.hi, dCapI.hi⟩ bChI)
        (DInterval.mul hChI loPt)).hi
      have hbud_le : spec.gCharge.toReal * (a0 + a1) ≤ budHi.toReal := by
        have hdCap_m := DInterval.mem_ofURat hdCap_v
        have hbCh_m := DInterval.mem_ofURat hbc_v
        have hhCh_m := DInterval.mem_ofURat hhc_v
        have hm := DInterval.mem_sub
          (DInterval.mem_sub (pt1011_mem dCapI.hi) hbCh_m)
          (DInterval.mem_mul hhCh_m (pt1011_mem loI.lo))
        have hh_le : spec.hCharge.toReal * loI.lo.toReal ≤ spec.hCharge.toReal * lam :=
          mul_le_mul_of_nonneg_left hlamI_m.1 spec.hCharge.toReal_nonneg
        linarith only [hbud_raw, hyp.defect_le, hdCap_m.2, hm.2, hh_le]
      by_cases hbud_neg : SInt.blt budHi SInt.zero = true
      · have hlt := (SInt.blt_iff_toReal_lt budHi SInt.zero).mp hbud_neg
        rw [SInt.toReal_zero] at hlt
        have hg_pos : 0 < spec.gCharge.toReal := URat.toReal_pos_of_pos hgc_pos
        have hnn : 0 ≤ spec.gCharge.toReal * (a0 + a1) :=
          mul_nonneg hg_pos.le (add_nonneg ha0_nn ha1_nn)
        linarith only [hbud_le, hlt, hnn]
      · simp only [hbud_neg, Bool.false_eq_true, ↓reduceIte] at hok
        set dAffS := (DInterval.mul d0I (DInterval.sub one (DInterval.divPos loPt lamMaxI))).hi
        set dBudS := (DInterval.divPos ⟨budHi, budHi⟩ gChI).hi
        set dS := SInt.min dAffS dBudS
        have hdAff_ge : a0 + a1 ≤ dAffS.toReal := by
          have hd0_m := DInterval.mem_ofURat hd0_v
          have hlamM_m := DInterval.mem_ofURat hlamM_v
          have hm := DInterval.mem_mul hd0_m
            (DInterval.mem_sub (DInterval.mem_ofNat 1)
              (DInterval.mem_divPos hlamM_pg (pt1011_mem loI.lo) hlamM_m))
          rw [Nat.cast_one] at hm
          have hlamM_pos_r : 0 < spec.lamMax.toReal := URat.toReal_pos_of_pos hlamM_pos
          have hq_le : loI.lo.toReal / spec.lamMax.toReal ≤ lam / spec.lamMax.toReal :=
            div_le_div_of_nonneg_right hlamI_m.1 hlamM_pos_r.le
          have h1 : spec.d0.toReal * (1 - lam / spec.lamMax.toReal) ≤
              spec.d0.toReal * (1 - loI.lo.toReal / spec.lamMax.toReal) :=
            mul_le_mul_of_nonneg_left (by linarith only [hq_le]) spec.d0.toReal_nonneg
          exact haff_raw.trans (h1.trans hm.2)
        have hdBud_ge : a0 + a1 ≤ dBudS.toReal := by
          have hgCh_m := DInterval.mem_ofURat hgc_v
          have hm := DInterval.mem_divPos hgCh_pg (pt1011_mem budHi) hgCh_m
          have hg_pos : 0 < spec.gCharge.toReal := URat.toReal_pos_of_pos hgc_pos
          have h1 : a0 + a1 ≤ budHi.toReal / spec.gCharge.toReal :=
            (le_div_iff₀ hg_pos).mpr (by linarith only [hbud_le])
          exact h1.trans hm.2
        have hdS_ge : a0 + a1 ≤ dS.toReal := by
          dsimp [dS]; rw [SInt.toReal_min]; exact le_min hdAff_ge hdBud_ge
        by_cases hdS_neg : SInt.blt dS SInt.zero = true
        · have hlt := (SInt.blt_iff_toReal_lt dS SInt.zero).mp hdS_neg
          rw [SInt.toReal_zero] at hlt
          linarith only [ha0_nn, ha1_nn, hdS_ge, hlt]
        · simp only [hdS_neg, Bool.false_eq_true, ↓reduceIte] at hok
          set dPt : DInterval := ⟨dS, dS⟩
          by_cases hd_pg : dPt.posGuard = true
          · simp only [hd_pg, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
            have hd_pos : 0 < dS.toReal := (DInterval.posGuard_iff dPt).mp hd_pg
            set alI := DInterval.ofURat b.alL
            set ahI := DInterval.ofURat b.alU
            set bLo := SInt.min
              (SInt.min (evalJointBCornerLoDI plI alI dS) (evalJointBCornerLoDI plI ahI dS))
              (SInt.min (evalJointBCornerLoDI puI alI dS) (evalJointBCornerLoDI puI ahI dS))
            set vlLo : DInterval := ⟨vlI.lo, vlI.lo⟩
            set vhHi : DInterval := ⟨vhI.hi, vhI.hi⟩
            cases hsrQ : DInterval.sqrtChecked (DInterval.sub one plI) with
            | none => rw [hsrQ] at hok; simp at hok
            | some srQ =>
              rw [hsrQ] at hok
              cases hsrP : DInterval.sqrtChecked puI with
              | none => rw [hsrP] at hok; simp at hok
              | some srP =>
                rw [hsrP] at hok
                cases hvh32 : DInterval.sqrtChecked (DInterval.pow vhHi 3) with
                | none => rw [hvh32] at hok; simp at hok
                | some vh32 =>
                  rw [hvh32] at hok
                  cases hsrVh : DInterval.sqrtChecked vhHi with
                  | none => rw [hsrVh] at hok; simp at hok
                  | some srVh =>
                    rw [hsrVh] at hok
                    cases hsrVl : DInterval.sqrtChecked vlLo with
                    | none => rw [hsrVl] at hok; simp at hok
                    | some srVl =>
                      rw [hsrVl] at hok
                      dsimp only at hok
                      set srQHi : DInterval := ⟨srQ.hi, srQ.hi⟩
                      set srPHi : DInterval := ⟨srP.hi, srP.hi⟩
                      set srVlLo : DInterval := ⟨srVl.lo, srVl.lo⟩
                      by_cases hpg3 : (srQHi.posGuard && srPHi.posGuard && srVlLo.posGuard) = true
                      · simp only [hpg3, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
                        simp only [Bool.and_eq_true] at hpg3
                        rcases hpg3 with ⟨⟨hsrQ_pg, hsrP_pg⟩, hsrVl_pg⟩
                        set den8 := DInterval.mulNat 8 srVlLo
                        by_cases hden8_pg : den8.posGuard = true
                        · simp only [hden8_pg, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
                          have hplI := DInterval.mem_ofURat hpLv
                          have hpuI := DInterval.mem_ofURat hpUv
                          have halI := DInterval.mem_ofURat halLv
                          have hahI := DInterval.mem_ofURat halUv
                          have hrhI := DInterval.mem_ofURat hrhoHi_v
                          have hα_unit : α ∈ Icc (0 : ℝ) 1 := ⟨hal0.trans hα_box.1, hα_box.2.trans halU1⟩
                          -- 1. `bLo ≤ Bstar`:
                          have hbLo_le : bLo.toReal ≤
                              3 * p * (1 - α) + 3 * (1 - p) * α - dS.toReal * max α (1 - α) := by
                            have hc00 := evalJointBCornerLoDI_sound hd_pos.le hplI halI
                            have hc01 := evalJointBCornerLoDI_sound hd_pos.le hplI hahI
                            have hc10 := evalJointBCornerLoDI_sound hd_pos.le hpuI halI
                            have hc11 := evalJointBCornerLoDI_sound hd_pos.le hpuI hahI
                            have h4 := joint_bstar_ge_corners hd_pos.le hp_box hα_box
                            dsimp only at h4
                            have hmin : bLo.toReal ≤ min
                                (min (3 * b.pL.toReal * (1 - b.alL.toReal) +
                                      3 * (1 - b.pL.toReal) * b.alL.toReal -
                                      dS.toReal * max b.alL.toReal (1 - b.alL.toReal))
                                     (3 * b.pL.toReal * (1 - b.alU.toReal) +
                                      3 * (1 - b.pL.toReal) * b.alU.toReal -
                                      dS.toReal * max b.alU.toReal (1 - b.alU.toReal)))
                                (min (3 * b.pU.toReal * (1 - b.alL.toReal) +
                                      3 * (1 - b.pU.toReal) * b.alL.toReal -
                                      dS.toReal * max b.alL.toReal (1 - b.alL.toReal))
                                     (3 * b.pU.toReal * (1 - b.alU.toReal) +
                                      3 * (1 - b.pU.toReal) * b.alU.toReal -
                                      dS.toReal * max b.alU.toReal (1 - b.alU.toReal))) := by
                              dsimp [bLo]
                              simp only [SInt.toReal_min]
                              exact min_le_min (min_le_min hc00 hc01) (min_le_min hc10 hc11)
                            exact hmin.trans h4
                          -- 2. `hOverDLo ≤ Hstar / dS.toReal`:
                          set r0Lo := (DInterval.divPos one srQHi).lo
                          set r1Lo := (DInterval.divPos one srPHi).lo
                          set sumLo := SInt.maxZero
                            (SInt.min (evalJointHRootLoDI alI r0Lo r1Lo) (evalJointHRootLoDI ahI r0Lo r1Lo))
                          set hStarLo := (DInterval.sq ⟨sumLo, sumLo⟩).lo
                          set hOverDLo := (DInterval.divPos ⟨hStarLo, hStarLo⟩ dPt).lo
                          have hp_ioo := hP.real_positive_weight_mem_Ioo
                          have hp_coe : p = (P : Measure ℝ).real (Ioi (0 : ℝ)) := by
                            simp [p, measureReal_def, ← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
                          rw [← hp_coe] at hp_ioo
                          have hsrQ_m := DInterval.mem_sqrtChecked hsrQ
                            (by simpa [one] using DInterval.mem_sub (DInterval.mem_ofNat 1) hplI)
                          have hsrP_m := DInterval.mem_sqrtChecked hsrP hpuI
                          have hr0_le : r0Lo.toReal ≤ 1 / Real.sqrt (1 - p) := by
                            have hm := DInterval.mem_divPos hsrQ_pg (DInterval.mem_ofNat 1) (pt1011_mem srQ.hi)
                            rw [Nat.cast_one] at hm
                            have hsq_pos : 0 < Real.sqrt (1 - p) := Real.sqrt_pos.mpr (by linarith [hp_ioo.2])
                            have hsq_le : Real.sqrt (1 - p) ≤ srQ.hi.toReal :=
                              (Real.sqrt_le_sqrt (by linarith [hp_box.1])).trans hsrQ_m.2
                            exact hm.1.trans (div_le_div_of_nonneg_left zero_le_one hsq_pos hsq_le)
                          have hr1_le : r1Lo.toReal ≤ 1 / Real.sqrt p := by
                            have hm := DInterval.mem_divPos hsrP_pg (DInterval.mem_ofNat 1) (pt1011_mem srP.hi)
                            rw [Nat.cast_one] at hm
                            have hsq_pos : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp_ioo.1
                            have hsq_le : Real.sqrt p ≤ srP.hi.toReal :=
                              (Real.sqrt_le_sqrt hp_box.2).trans hsrP_m.2
                            exact hm.1.trans (div_le_div_of_nonneg_left zero_le_one hsq_pos hsq_le)
                          have hsum_le : sumLo.toReal ≤
                              (1 - α) / Real.sqrt (1 - p) + α / Real.sqrt p := by
                            have hevL : (evalJointHRootLoDI alI r0Lo r1Lo).toReal ≤
                                (1 - b.alL.toReal) * r0Lo.toReal + b.alL.toReal * r1Lo.toReal := by
                              unfold evalJointHRootLoDI
                              exact (DInterval.mem_add
                                (DInterval.mem_mul
                                  (by simpa [one] using DInterval.mem_sub (DInterval.mem_ofNat 1) halI)
                                  (pt1011_mem r0Lo))
                                (DInterval.mem_mul halI (pt1011_mem r1Lo))).1
                            have hevU : (evalJointHRootLoDI ahI r0Lo r1Lo).toReal ≤
                                (1 - b.alU.toReal) * r0Lo.toReal + b.alU.toReal * r1Lo.toReal := by
                              unfold evalJointHRootLoDI
                              exact (DInterval.mem_add
                                (DInterval.mem_mul
                                  (by simpa [one] using DInterval.mem_sub (DInterval.mem_ofNat 1) hahI)
                                  (pt1011_mem r0Lo))
                                (DInterval.mem_mul hahI (pt1011_mem r1Lo))).1
                            have haff := affine_ge_min_endpoints
                              (m := r1Lo.toReal - r0Lo.toReal) (b := r0Lo.toReal) hα_box
                            have hmin_r : min ((1 - b.alL.toReal) * r0Lo.toReal + b.alL.toReal * r1Lo.toReal)
                                              ((1 - b.alU.toReal) * r0Lo.toReal + b.alU.toReal * r1Lo.toReal) ≤
                                (1 - α) * r0Lo.toReal + α * r1Lo.toReal := by
                              have e1 : (1 - b.alL.toReal) * r0Lo.toReal + b.alL.toReal * r1Lo.toReal =
                                  (r1Lo.toReal - r0Lo.toReal) * b.alL.toReal + r0Lo.toReal := by ring
                              have e2 : (1 - b.alU.toReal) * r0Lo.toReal + b.alU.toReal * r1Lo.toReal =
                                  (r1Lo.toReal - r0Lo.toReal) * b.alU.toReal + r0Lo.toReal := by ring
                              have e3 : (1 - α) * r0Lo.toReal + α * r1Lo.toReal =
                                  (r1Lo.toReal - r0Lo.toReal) * α + r0Lo.toReal := by ring
                              rw [e1, e2, e3]; exact haff
                            have hstep1 : (SInt.min (evalJointHRootLoDI alI r0Lo r1Lo)
                                (evalJointHRootLoDI ahI r0Lo r1Lo)).toReal ≤
                                (1 - α) / Real.sqrt (1 - p) + α / Real.sqrt p := by
                              rw [SInt.toReal_min]
                              have h1 := mul_le_mul_of_nonneg_left hr0_le (sub_nonneg.mpr hα_unit.2)
                              have h2 := mul_le_mul_of_nonneg_left hr1_le hα_unit.1
                              have h3 := (min_le_min hevL hevU).trans hmin_r
                              linarith only [h1, h2, h3,
                                show (1 - α) * (1 / Real.sqrt (1 - p)) = (1 - α) / Real.sqrt (1 - p) by ring,
                                show α * (1 / Real.sqrt p) = α / Real.sqrt p by ring]
                            dsimp [sumLo]; rw [SInt.toReal_maxZero]
                            have hnn_rhs : 0 ≤ (1 - α) / Real.sqrt (1 - p) + α / Real.sqrt p :=
                              add_nonneg (div_nonneg (sub_nonneg.mpr hα_unit.2) (Real.sqrt_nonneg _))
                                (div_nonneg hα_unit.1 (Real.sqrt_nonneg _))
                            exact max_le hnn_rhs hstep1
                          have hsum_nn : 0 ≤ sumLo.toReal := by
                            dsimp [sumLo]; rw [SInt.toReal_maxZero]; exact le_max_left 0 _
                          have hhStar_le : hStarLo.toReal ≤
                              ((1 - α) / Real.sqrt (1 - p) + α / Real.sqrt p) ^ 2 := by
                            have hm := (DInterval.mem_sq (pt1011_mem sumLo)).1
                            exact hm.trans (pow_le_pow_left₀ hsum_nn hsum_le 2)
                          have hhOverD_le : hOverDLo.toReal ≤
                              ((1 - α) / Real.sqrt (1 - p) + α / Real.sqrt p) ^ 2 / dS.toReal := by
                            have hm := (DInterval.mem_divPos hd_pg (pt1011_mem hStarLo) (pt1011_mem dS)).1
                            exact hm.trans (div_le_div_of_nonneg_right hhStar_le hd_pos.le)
                          -- 3. `c0Lo`, `c1Lo`, `c2Lo`:
                          have hv_bounds := hv_all p hp_box
                          have hvl_pos : 0 < vlI.lo.toReal := (DInterval.posGuard_iff vlI).mp hvl_pg
                          have hv_pos : 0 < v := hvl_pos.trans_le (hvlI.1.trans hv_bounds.1)
                          have hvh32_m := DInterval.mem_sqrtChecked hvh32
                            (DInterval.mem_pow (pt1011_mem vhI.hi) 3)
                          have hsrVh_m := DInterval.mem_sqrtChecked hsrVh (pt1011_mem vhI.hi)
                          have hsrVl_m := DInterval.mem_sqrtChecked hsrVl (pt1011_mem vlI.lo)
                          have hv32_le : v ^ (3 / 2 : ℝ) ≤ vh32.hi.toReal := by
                            have hv32_eq : v ^ (3 / 2 : ℝ) = Real.sqrt (v ^ 3) := by
                              have hv3_eq : v ^ 3 = (v * Real.sqrt v) ^ 2 := by
                                calc
                                  v ^ 3 = v ^ 2 * v := by ring
                                  _ = v ^ 2 * (Real.sqrt v) ^ 2 := by rw [Real.sq_sqrt hv_pos.le]
                                  _ = (v * Real.sqrt v) ^ 2 := by ring
                              rw [rpow_three_halves_eq_mul_sqrt hv_pos.le, hv3_eq,
                                  Real.sqrt_sq (by positivity)]
                            rw [hv32_eq]
                            have hcub : v ^ 3 ≤ vhI.hi.toReal ^ 3 :=
                              pow_le_pow_left₀ hv_pos.le (hv_bounds.2.trans hvhI.2) 3
                            exact (Real.sqrt_le_sqrt hcub).trans hvh32_m.2
                          set c0Lo := (DInterval.sub
                            (DInterval.mul vlLo (DInterval.sub one (DInterval.mulNat 2 vlLo)))
                            (DInterval.mul rhI vh32)).lo
                          have hc0_le : c0Lo.toReal ≤ v * (1 - 2 * v) - spec.rhoHi.toReal * v ^ (3 / 2 : ℝ) := by
                            have hv12 : vlI.lo.toReal * (1 - 2 * vlI.lo.toReal) ≤ v * (1 - 2 * v) :=
                              (v_one_sub_two_v_mem_Icc hvl_pos.le hvh_q
                                ⟨hvlI.1.trans hv_bounds.1, hv_bounds.2.trans hvhI.2⟩).1
                            have hmul_le : spec.rhoHi.toReal * v ^ (3 / 2 : ℝ) ≤
                                spec.rhoHi.toReal * vh32.hi.toReal :=
                              mul_le_mul_of_nonneg_left hv32_le spec.rhoHi.toReal_nonneg
                            have hm_lo : c0Lo.toReal ≤
                                vlI.lo.toReal * (1 - 2 * vlI.lo.toReal) -
                                  spec.rhoHi.toReal * vh32.hi.toReal := by
                              have hvh32_hi_mem : vh32.mem vh32.hi.toReal :=
                                ⟨hvh32_m.1.trans hvh32_m.2, le_rfl⟩
                              have hm := DInterval.mem_sub
                                (DInterval.mem_mul (pt1011_mem vlI.lo)
                                  (DInterval.mem_sub (DInterval.mem_ofNat 1)
                                    (DInterval.mem_mulNat 2 (pt1011_mem vlI.lo))))
                                (DInterval.mem_mul hrhI hvh32_hi_mem)
                              rw [Nat.cast_one, Nat.cast_ofNat] at hm
                              exact hm.1
                            linarith only [hm_lo, hv12, hmul_le]
                          set c1Lo := (DInterval.sub ⟨bLo, bLo⟩
                            (DInterval.divNat (DInterval.mulNat 3
                              (DInterval.mul ⟨rhI.hi, rhI.hi⟩ ⟨srVh.hi, srVh.hi⟩)) 2)).lo
                          have hc1_le : c1Lo.toReal ≤
                              (3 * p * (1 - α) + 3 * (1 - p) * α - dS.toReal * max α (1 - α)) -
                                (3 / 2 : ℝ) * spec.rhoHi.toReal * Real.sqrt v := by
                            have hm := DInterval.mem_sub (pt1011_mem bLo)
                              (DInterval.mem_divNat
                                (DInterval.mem_mulNat 3
                                  (DInterval.mem_mul (pt1011_mem rhI.hi) (pt1011_mem srVh.hi)))
                                (by decide : 1 ≤ 2))
                            rw [Nat.cast_ofNat, Nat.cast_ofNat] at hm
                            have hsqv_le : Real.sqrt v ≤ srVh.hi.toReal :=
                              (Real.sqrt_le_sqrt (hv_bounds.2.trans hvhI.2)).trans hsrVh_m.2
                            have hprod : spec.rhoHi.toReal * Real.sqrt v ≤ rhI.hi.toReal * srVh.hi.toReal :=
                              mul_le_mul hrhI.2 hsqv_le (Real.sqrt_nonneg _)
                                (spec.rhoHi.toReal_nonneg.trans hrhI.2)
                            linarith only [hm.1, hbLo_le, hprod]
                          set c2Lo := (DInterval.sub ⟨hOverDLo, hOverDLo⟩
                            (DInterval.divPos (DInterval.mulNat 3 ⟨rhI.hi, rhI.hi⟩) den8)).lo
                          have hc2_le : c2Lo.toReal ≤
                              ((1 - α) / Real.sqrt (1 - p) + α / Real.sqrt p) ^ 2 / dS.toReal -
                                (3 / 8 : ℝ) * spec.rhoHi.toReal / Real.sqrt v := by
                            have hm := DInterval.mem_sub (pt1011_mem hOverDLo)
                              (DInterval.mem_divPos hden8_pg
                                (DInterval.mem_mulNat 3 (pt1011_mem rhI.hi))
                                (DInterval.mem_mulNat 8 (pt1011_mem srVl.lo)))
                            rw [Nat.cast_ofNat, Nat.cast_ofNat] at hm
                            have hsrVl_pos : 0 < srVl.lo.toReal := (DInterval.posGuard_iff srVlLo).mp hsrVl_pg
                            have hsqv_ge : srVl.lo.toReal ≤ Real.sqrt v :=
                              hsrVl_m.1.trans (Real.sqrt_le_sqrt (hvlI.1.trans hv_bounds.1))
                            have hdiv_le : (3 / 8 : ℝ) * spec.rhoHi.toReal / Real.sqrt v ≤
                                (3 * rhI.hi.toReal) / (8 * srVl.lo.toReal) := by
                              have h1 : (3 / 8 : ℝ) * spec.rhoHi.toReal / Real.sqrt v =
                                  (3 * spec.rhoHi.toReal) / (8 * Real.sqrt v) := by ring
                              rw [h1]
                              exact (div_le_div_of_nonneg_right
                                (by linarith [hrhI.2]) (by positivity)).trans
                                (div_le_div_of_nonneg_left
                                  (by linarith [spec.rhoHi.toReal_nonneg, hrhI.2])
                                  (by positivity) (by linarith [hsqv_ge]))
                            linarith only [hm.1, hhOverD_le, hdiv_le]
                          -- 4. Combine with `common_inward_rho_lower_bound` and `rpow_three_halves_le_taylor_quad`:
                          have hinw := common_inward_rho_lower_bound hP hd_pos hdS_ge hB0 hB1 hα_unit hα0 hα1
                          dsimp only at hinw
                          have htay := mul_le_mul_of_nonneg_left
                            (rpow_three_halves_le_taylor_quad hv_pos hs_nn) spec.rhoHi.toReal_nonneg
                          have hrho_vs : thirdAbsoluteMoment P * (v + s) ^ (3 / 2 : ℝ) ≤
                              spec.rhoHi.toReal * (v + s) ^ (3 / 2 : ℝ) :=
                            mul_le_mul_of_nonneg_right hyp.rho_hi (Real.rpow_nonneg (by positivity) _)
                          have hquad_nonpos : c0Lo.toReal + c1Lo.toReal * s + c2Lo.toReal * s ^ 2 ≤ 0 := by
                            have hc1s := mul_le_mul_of_nonneg_right hc1_le hs_nn
                            have hc2s := mul_le_mul_of_nonneg_right hc2_le (sq_nonneg s)
                            have hdiv_d : ((1 - α) / Real.sqrt (1 - p) + α / Real.sqrt p) ^ 2 * s ^ 2 / dS.toReal =
                                (((1 - α) / Real.sqrt (1 - p) + α / Real.sqrt p) ^ 2 / dS.toReal) * s ^ 2 := by ring
                            linarith only [hinw, hrho_vs, htay, hc0_le, hc1s, hc2s, hdiv_d,
                              show spec.rhoHi.toReal * (v ^ (3 / 2 : ℝ) + (3 / 2 : ℝ) * Real.sqrt v * s +
                                  (3 / 8 : ℝ) * s ^ 2 / Real.sqrt v) =
                                spec.rhoHi.toReal * v ^ (3 / 2 : ℝ) +
                                  ((3 / 2 : ℝ) * spec.rhoHi.toReal * Real.sqrt v) * s +
                                  ((3 / 8 : ℝ) * spec.rhoHi.toReal / Real.sqrt v) * s ^ 2 by ring]
                          -- 5. Lower-bound `Q(s) = c0Lo + c1Lo * s + c2Lo * s^2` by `qMin > 0`:
                          have hevalQ : ∀ (xS : SInt),
                              (evalJointQuadAtLoDI c0Lo c1Lo c2Lo ⟨xS, xS⟩).toReal ≤
                                c0Lo.toReal + c1Lo.toReal * xS.toReal + c2Lo.toReal * xS.toReal ^ 2 := fun xS => by
                            unfold evalJointQuadAtLoDI
                            have hm := DInterval.mem_add (pt1011_mem c0Lo)
                              (DInterval.mem_add (DInterval.mem_mul (pt1011_mem c1Lo) (pt1011_mem xS))
                                (DInterval.mem_mul (pt1011_mem c2Lo) (DInterval.mem_sq (pt1011_mem xS))))
                            linarith only [hm.1]
                          set sLoPt : DInterval := ⟨sI.lo, sI.lo⟩
                          set sHiPt : DInterval := ⟨sI.hi, sI.hi⟩
                          set qMin : SInt :=
                            if SInt.ble c2Lo SInt.zero then
                              SInt.min (evalJointQuadAtLoDI c0Lo c1Lo c2Lo sLoPt)
                                       (evalJointQuadAtLoDI c0Lo c1Lo c2Lo sHiPt)
                            else
                              let c2Pt : DInterval := ⟨c2Lo, c2Lo⟩
                              let dLo := (DInterval.add ⟨c1Lo, c1Lo⟩
                                (DInterval.mulNat 2 (DInterval.mul c2Pt sLoPt))).lo
                              let dHi := (DInterval.add ⟨c1Lo, c1Lo⟩
                                (DInterval.mulNat 2 (DInterval.mul c2Pt sHiPt))).hi
                              if SInt.ble SInt.zero dLo then
                                evalJointQuadAtLoDI c0Lo c1Lo c2Lo sLoPt
                              else if SInt.ble dHi SInt.zero then
                                evalJointQuadAtLoDI c0Lo c1Lo c2Lo sHiPt
                              else
                                let den4 := DInterval.mulNat 4 c2Pt
                                if den4.posGuard then
                                  (DInterval.sub ⟨c0Lo, c0Lo⟩
                                    (DInterval.divPos (DInterval.sq ⟨c1Lo, c1Lo⟩) den4)).lo
                                else SInt.zero
                          have hqMin_pos : 0 < qMin.toReal := by
                            have := (SInt.blt_iff_toReal_lt SInt.zero qMin).mp hok
                            rwa [SInt.toReal_zero] at this
                          have hqMin_le : qMin.toReal ≤ c0Lo.toReal + c1Lo.toReal * s + c2Lo.toReal * s ^ 2 := by
                            dsimp [qMin]
                            split_ifs with hc2_le0 hdLo_nn hdHi_np hden4_pg
                            · -- Concave (`c2Lo ≤ 0`):
                              have hc2_np : c2Lo.toReal ≤ 0 := by
                                have := (SInt.ble_iff_toReal_le c2Lo SInt.zero).mp hc2_le0
                                rwa [SInt.toReal_zero] at this
                              rw [SInt.toReal_min]
                              by_cases heq_s : sI.lo.toReal = sI.hi.toReal
                              · have hs_eq : s = sI.lo.toReal := le_antisymm (hsI_m.2.trans_eq heq_s.symm) hsI_m.1
                                rw [hs_eq]
                                exact (min_le_left _ _).trans (hevalQ sI.lo)
                              · have hlt_s : sI.lo.toReal < sI.hi.toReal :=
                                  lt_of_le_of_ne (hsI_m.1.trans hsI_m.2) heq_s
                                set t := (s - sI.lo.toReal) / (sI.hi.toReal - sI.lo.toReal)
                                have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hsI_m.1) (sub_pos.mpr hlt_s).le
                                have ht1 : 0 ≤ 1 - t := by
                                  have : t ≤ 1 := (div_le_one (sub_pos.mpr hlt_s)).mpr (by linarith [hsI_m.2])
                                  linarith
                                have hs_comb : s = (1 - t) * sI.lo.toReal + t * sI.hi.toReal := by
                                  dsimp [t]; field_simp [(sub_pos.mpr hlt_s).ne']; ring
                                have hconc : (1 - t) * (c0Lo.toReal + c1Lo.toReal * sI.lo.toReal + c2Lo.toReal * sI.lo.toReal ^ 2) +
                                    t * (c0Lo.toReal + c1Lo.toReal * sI.hi.toReal + c2Lo.toReal * sI.hi.toReal ^ 2) ≤
                                    c0Lo.toReal + c1Lo.toReal * s + c2Lo.toReal * s ^ 2 := by
                                  have hdiff : (c0Lo.toReal + c1Lo.toReal * s + c2Lo.toReal * s ^ 2) -
                                      ((1 - t) * (c0Lo.toReal + c1Lo.toReal * sI.lo.toReal + c2Lo.toReal * sI.lo.toReal ^ 2) +
                                       t * (c0Lo.toReal + c1Lo.toReal * sI.hi.toReal + c2Lo.toReal * sI.hi.toReal ^ 2)) =
                                      (-c2Lo.toReal) * (t * (1 - t) * (sI.hi.toReal - sI.lo.toReal) ^ 2) := by
                                    rw [hs_comb]; ring
                                  have hnn : 0 ≤ (-c2Lo.toReal) * (t * (1 - t) * (sI.hi.toReal - sI.lo.toReal) ^ 2) :=
                                    mul_nonneg (by linarith) (by positivity)
                                  linarith only [hdiff, hnn]
                                have hmin_comb : min (evalJointQuadAtLoDI c0Lo c1Lo c2Lo sLoPt).toReal
                                    (evalJointQuadAtLoDI c0Lo c1Lo c2Lo sHiPt).toReal ≤
                                    (1 - t) * (c0Lo.toReal + c1Lo.toReal * sI.lo.toReal + c2Lo.toReal * sI.lo.toReal ^ 2) +
                                    t * (c0Lo.toReal + c1Lo.toReal * sI.hi.toReal + c2Lo.toReal * sI.hi.toReal ^ 2) := by
                                  set qLoVal := (evalJointQuadAtLoDI c0Lo c1Lo c2Lo sLoPt).toReal
                                  set qHiVal := (evalJointQuadAtLoDI c0Lo c1Lo c2Lo sHiPt).toReal
                                  set m := min qLoVal qHiVal
                                  have h1 := mul_le_mul_of_nonneg_left ((min_le_left qLoVal qHiVal).trans (hevalQ sI.lo)) ht1
                                  have h2 := mul_le_mul_of_nonneg_left ((min_le_right qLoVal qHiVal).trans (hevalQ sI.hi)) ht0
                                  linarith only [h1, h2, show (1 - t) * m + t * m = m by ring]
                                exact hmin_comb.trans hconc
                            · -- `c2Lo > 0` and `0 ≤ dLo ≤ c1Lo + 2 c2Lo sI.lo`:
                              have hc2_pos : 0 < c2Lo.toReal := by
                                by_contra hle
                                exact hc2_le0 ((SInt.ble_iff_toReal_le c2Lo SInt.zero).mpr
                                  (by rw [SInt.toReal_zero]; exact not_lt.mp hle))
                              have hdLo_m := DInterval.mem_add (pt1011_mem c1Lo)
                                (DInterval.mem_mulNat 2 (DInterval.mem_mul (pt1011_mem c2Lo) (pt1011_mem sI.lo)))
                              rw [Nat.cast_ofNat] at hdLo_m
                              have hdLo_0 : 0 ≤ (DInterval.add ⟨c1Lo, c1Lo⟩
                                  (DInterval.mulNat 2 (DInterval.mul ⟨c2Lo, c2Lo⟩ sLoPt))).lo.toReal := by
                                have h0 := (SInt.ble_iff_toReal_le SInt.zero _).mp hdLo_nn
                                rwa [SInt.toReal_zero] at h0
                              have hdLo_r : 0 ≤ c1Lo.toReal + 2 * (c2Lo.toReal * sI.lo.toReal) :=
                                hdLo_0.trans hdLo_m.1
                              have hinc : c0Lo.toReal + c1Lo.toReal * sI.lo.toReal + c2Lo.toReal * sI.lo.toReal ^ 2 ≤
                                  c0Lo.toReal + c1Lo.toReal * s + c2Lo.toReal * s ^ 2 := by
                                have hid : (c0Lo.toReal + c1Lo.toReal * s + c2Lo.toReal * s ^ 2) -
                                    (c0Lo.toReal + c1Lo.toReal * sI.lo.toReal + c2Lo.toReal * sI.lo.toReal ^ 2) =
                                    (s - sI.lo.toReal) * ((c1Lo.toReal + 2 * (c2Lo.toReal * sI.lo.toReal)) +
                                      c2Lo.toReal * (s - sI.lo.toReal)) := by ring
                                have hnn : 0 ≤ (s - sI.lo.toReal) *
                                    ((c1Lo.toReal + 2 * (c2Lo.toReal * sI.lo.toReal)) +
                                      c2Lo.toReal * (s - sI.lo.toReal)) :=
                                  mul_nonneg (sub_nonneg.mpr hsI_m.1)
                                    (add_nonneg hdLo_r (mul_nonneg hc2_pos.le (sub_nonneg.mpr hsI_m.1)))
                                linarith only [hid, hnn]
                              exact (hevalQ sI.lo).trans hinc
                            · -- `c2Lo > 0` and `c1Lo + 2 c2Lo sI.hi ≤ dHi ≤ 0`:
                              have hc2_pos : 0 < c2Lo.toReal := by
                                by_contra hle
                                exact hc2_le0 ((SInt.ble_iff_toReal_le c2Lo SInt.zero).mpr
                                  (by rw [SInt.toReal_zero]; exact not_lt.mp hle))
                              have hdHi_m := DInterval.mem_add (pt1011_mem c1Lo)
                                (DInterval.mem_mulNat 2 (DInterval.mem_mul (pt1011_mem c2Lo) (pt1011_mem sI.hi)))
                              rw [Nat.cast_ofNat] at hdHi_m
                              have hdHi_0 : (DInterval.add ⟨c1Lo, c1Lo⟩
                                  (DInterval.mulNat 2 (DInterval.mul ⟨c2Lo, c2Lo⟩ sHiPt))).hi.toReal ≤ 0 := by
                                have h0 := (SInt.ble_iff_toReal_le _ SInt.zero).mp hdHi_np
                                rwa [SInt.toReal_zero] at h0
                              have hdHi_r : c1Lo.toReal + 2 * (c2Lo.toReal * sI.hi.toReal) ≤ 0 :=
                                hdHi_m.2.trans hdHi_0
                              have hdec : c0Lo.toReal + c1Lo.toReal * sI.hi.toReal + c2Lo.toReal * sI.hi.toReal ^ 2 ≤
                                  c0Lo.toReal + c1Lo.toReal * s + c2Lo.toReal * s ^ 2 := by
                                have hid : (c0Lo.toReal + c1Lo.toReal * s + c2Lo.toReal * s ^ 2) -
                                    (c0Lo.toReal + c1Lo.toReal * sI.hi.toReal + c2Lo.toReal * sI.hi.toReal ^ 2) =
                                    (sI.hi.toReal - s) * (-(c1Lo.toReal + 2 * (c2Lo.toReal * sI.hi.toReal)) +
                                      c2Lo.toReal * (sI.hi.toReal - s)) := by ring
                                have hnn : 0 ≤ (sI.hi.toReal - s) *
                                    (-(c1Lo.toReal + 2 * (c2Lo.toReal * sI.hi.toReal)) +
                                      c2Lo.toReal * (sI.hi.toReal - s)) :=
                                  mul_nonneg (sub_nonneg.mpr hsI_m.2)
                                    (add_nonneg (by linarith) (mul_nonneg hc2_pos.le (sub_nonneg.mpr hsI_m.2)))
                                linarith only [hid, hnn]
                              exact (hevalQ sI.hi).trans hdec
                            · -- Interior vertex `c0Lo - c1Lo^2 / (4 c2Lo)`:
                              have hc2_pos : 0 < c2Lo.toReal := by
                                by_contra hle
                                exact hc2_le0 ((SInt.ble_iff_toReal_le c2Lo SInt.zero).mpr
                                  (by rw [SInt.toReal_zero]; exact not_lt.mp hle))
                              have hm := DInterval.mem_sub (pt1011_mem c0Lo)
                                (DInterval.mem_divPos hden4_pg
                                  (DInterval.mem_sq (pt1011_mem c1Lo))
                                  (DInterval.mem_mulNat 4 (pt1011_mem c2Lo)))
                              rw [Nat.cast_ofNat] at hm
                              have hvtx : c0Lo.toReal - c1Lo.toReal ^ 2 / (4 * c2Lo.toReal) ≤
                                  c0Lo.toReal + c1Lo.toReal * s + c2Lo.toReal * s ^ 2 := by
                                have hid : (c0Lo.toReal + c1Lo.toReal * s + c2Lo.toReal * s ^ 2) -
                                    (c0Lo.toReal - c1Lo.toReal ^ 2 / (4 * c2Lo.toReal)) =
                                    c2Lo.toReal * (s + c1Lo.toReal / (2 * c2Lo.toReal)) ^ 2 := by
                                  field_simp [hc2_pos.ne']; ring
                                have hnn : 0 ≤ c2Lo.toReal * (s + c1Lo.toReal / (2 * c2Lo.toReal)) ^ 2 :=
                                  mul_nonneg hc2_pos.le (sq_nonneg _)
                                linarith only [hid, hnn]
                              exact hm.1.trans hvtx
                            · -- `SInt.zero` fallback cannot pass `0 < qMin`:
                              exfalso
                              dsimp [qMin] at hok
                              rw [Bool.not_eq_true] at hc2_le0 hdLo_nn hdHi_np hden4_pg
                              simp only [hc2_le0, hdLo_nn, hdHi_np, hden4_pg, Bool.false_eq_true, ↓reduceIte] at hok
                              simp [SInt.blt, SInt.ble, SInt.zero] at hok
                          linarith only [hqMin_pos, hqMin_le, hquad_nonpos]
                        · rw [Bool.not_eq_true] at hden8_pg; rw [hden8_pg] at hok; simp at hok
                      · rw [Bool.not_eq_true] at hpg3; rw [hpg3] at hok; simp at hok
          · rw [Bool.not_eq_true] at hd_pg; rw [hd_pg] at hok; simp at hok
    · rw [Bool.not_eq_true] at hg1; rw [hg1] at hok; simp at hok
  · rw [Bool.not_eq_true] at hg0; rw [hg0] at hok; simp at hok

/-! ## 3. Soundness of `evalRhoVarFloorDI` -/

private theorem evalRhoVarCornerHiDI_sound {pIc aIc : DInterval} {o0S o1S : SInt} {p a : ℝ}
    (hp : pIc.mem p) (ha : aIc.mem a) :
    (3 * p + o0S.toReal) * (1 - a) + (3 * (1 - p) + o1S.toReal) * a ≤
      (evalRhoVarCornerHiDI pIc aIc o0S o1S).toReal := by
  unfold evalRhoVarCornerHiDI
  have hm := DInterval.mem_add
    (DInterval.mem_mul
      (DInterval.mem_add (DInterval.mem_mulNat 3 hp) (pt1011_mem o0S))
      (by simpa using DInterval.mem_sub (DInterval.mem_ofNat 1) ha))
    (DInterval.mem_mul
      (DInterval.mem_add
        (DInterval.mem_mulNat 3 (by simpa using DInterval.mem_sub (DInterval.mem_ofNat 1) hp))
        (pt1011_mem o1S))
      ha)
  rw [Nat.cast_ofNat] at hm
  exact hm.2

private theorem rhoVar_bilinear_le_corners {pL pU alL alU p α o0 o1 : ℝ}
    (hp : p ∈ Icc pL pU) (hα : α ∈ Icc alL alU) :
    let g := fun x a => (3 * x + o0) * (1 - a) + (3 * (1 - x) + o1) * a
    g p α ≤ max (max (g pL alL) (g pL alU)) (max (g pU alL) (g pU alU)) := by
  intro g
  have hα_max : g p α ≤ max (g p alL) (g p alU) := by
    have h := affine_le_max_endpoints (m := 3 - 6 * p + o1 - o0) (b := 3 * p + o0) hα
    have e1 : g p α = (3 - 6 * p + o1 - o0) * α + (3 * p + o0) := by dsimp [g]; ring
    have e2 : g p alL = (3 - 6 * p + o1 - o0) * alL + (3 * p + o0) := by dsimp [g]; ring
    have e3 : g p alU = (3 - 6 * p + o1 - o0) * alU + (3 * p + o0) := by dsimp [g]; ring
    rw [e1, e2, e3]; exact h
  have hp_L : g p alL ≤ max (g pL alL) (g pU alL) := by
    have h := affine_le_max_endpoints (m := 3 - 6 * alL)
      (b := o0 * (1 - alL) + (3 + o1) * alL) hp
    have e1 : g p alL = (3 - 6 * alL) * p + (o0 * (1 - alL) + (3 + o1) * alL) := by dsimp [g]; ring
    have e2 : g pL alL = (3 - 6 * alL) * pL + (o0 * (1 - alL) + (3 + o1) * alL) := by dsimp [g]; ring
    have e3 : g pU alL = (3 - 6 * alL) * pU + (o0 * (1 - alL) + (3 + o1) * alL) := by dsimp [g]; ring
    rw [e1, e2, e3]; exact h
  have hp_U : g p alU ≤ max (g pL alU) (g pU alU) := by
    have h := affine_le_max_endpoints (m := 3 - 6 * alU)
      (b := o0 * (1 - alU) + (3 + o1) * alU) hp
    have e1 : g p alU = (3 - 6 * alU) * p + (o0 * (1 - alU) + (3 + o1) * alU) := by dsimp [g]; ring
    have e2 : g pL alU = (3 - 6 * alU) * pL + (o0 * (1 - alU) + (3 + o1) * alU) := by dsimp [g]; ring
    have e3 : g pU alU = (3 - 6 * alU) * pU + (o0 * (1 - alU) + (3 + o1) * alU) := by dsimp [g]; ring
    rw [e1, e2, e3]; exact h
  refine hα_max.trans (max_le ?_ ?_)
  · exact hp_L.trans (max_le_max (le_max_left _ _) (le_max_left _ _))
  · exact hp_U.trans (max_le_max (le_max_right _ _) (le_max_right _ _))

private theorem rhoVar_A_mono {rl v0 t v : ℝ}
    (hrl : 0 ≤ rl) (hv0 : 0 ≤ v0) (hv : 0 ≤ v) (hle : v0 ≤ v)
    (_ht0 : 0 ≤ t) (ht : t ≤ Real.sqrt v0)
    (hmono : 1 ≤ (3 / 2 : ℝ) * rl * t + 4 * v0) :
    rl * (v0 * t) - v0 * (1 - 2 * v0) ≤ rl * (v * Real.sqrt v) - v * (1 - 2 * v) := by
  set x0 := Real.sqrt v0
  set y := Real.sqrt v
  have hx0_nn : 0 ≤ x0 := Real.sqrt_nonneg _
  have hy_nn : 0 ≤ y := Real.sqrt_nonneg _
  have hx0_sq : x0 ^ 2 = v0 := Real.sq_sqrt hv0
  have hy_sq : y ^ 2 = v := Real.sq_sqrt hv
  have hcub_diff : (3 / 2 : ℝ) * t * (v - v0) ≤ y ^ 3 - x0 ^ 3 := by
    have hid : (y ^ 3 - x0 ^ 3) - (3 / 2 : ℝ) * x0 * (y ^ 2 - x0 ^ 2) =
        (y - x0) ^ 2 * (y + x0 / 2) := by ring
    have hnn : 0 ≤ (y - x0) ^ 2 * (y + x0 / 2) := by positivity
    have h1 : (3 / 2 : ℝ) * t * (v - v0) ≤ (3 / 2 : ℝ) * x0 * (v - v0) :=
      mul_le_mul_of_nonneg_right (by linarith [ht]) (sub_nonneg.mpr hle)
    rw [← hx0_sq, ← hy_sq] at h1 ⊢
    linarith only [hid, hnn, h1]
  have hquart_diff : 4 * v0 * (v - v0) ≤ 2 * (v ^ 2 - v0 ^ 2) := by
    nlinarith [sq_nonneg (v - v0)]
  have hrl_cub := mul_le_mul_of_nonneg_left hcub_diff hrl
  have hv0_cub : v0 * t ≤ x0 ^ 3 :=
    calc v0 * t = x0 ^ 2 * t := by rw [hx0_sq]
      _ ≤ x0 ^ 2 * x0 := mul_le_mul_of_nonneg_left ht (sq_nonneg x0)
      _ = x0 ^ 3 := by ring
  have hrl_v0 := mul_le_mul_of_nonneg_left hv0_cub hrl
  have hv_cub : y ^ 3 = v * y := by rw [← hy_sq]; ring
  rw [hv_cub] at hrl_cub
  have hslope_nn : 0 ≤ ((3 / 2 : ℝ) * rl * t + 4 * v0 - 1) * (v - v0) :=
    mul_nonneg (by linarith only [hmono]) (sub_nonneg.mpr hle)
  linarith only [hrl_cub, hquart_diff, hrl_v0, hslope_nn,
    show rl * (v * y - x0 ^ 3) = rl * (v * y) - rl * x0 ^ 3 by ring,
    show rl * ((3 / 2 : ℝ) * t * (v - v0)) = (3 / 2 : ℝ) * rl * t * (v - v0) by ring,
    show ((3 / 2 : ℝ) * rl * t + 4 * v0 - 1) * (v - v0) =
      (3 / 2 : ℝ) * rl * t * (v - v0) + 4 * v0 * (v - v0) - (v - v0) by ring,
    show v * (1 - 2 * v) = v - 2 * v ^ 2 by ring,
    show v0 * (1 - 2 * v0) = v0 - 2 * v0 ^ 2 by ring]

set_option maxHeartbeats 400000 in
/-- **`evalRhoVarFloorDI` soundness:** under `FiniteCountHyp spec P H` and `b.mem`,
`(evalRhoVarFloorDI spec b).1 = true` is impossible (`False`), and when
`evalRhoVarFloorDI spec b = (false, lamLNew)`, `lamLNew.toReal ≤ n * signNoiseBudget P`. -/
theorem evalRhoVarFloorDI_sound {spec : FiniteCountSpec}
    {P : ProbabilityMeasure ℝ} {H : ℝ} (hyp : FiniteCountHyp spec P H)
    {b : Box5Shift} {α u : ℝ}
    (hα0 : (1 - (P (Ioi (0 : ℝ)) : ℝ)) * (∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P) =
      (1 - α) * Mixture.signNoiseBudget P)
    (hα1 : (P (Ioi (0 : ℝ)) : ℝ) * (∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P) =
      α * Mixture.signNoiseBudget P)
    (hb_mem : b.mem (P (Ioi (0 : ℝ)) : ℝ) ((spec.n : ℝ) * Mixture.signNoiseBudget P)
      α u (canonicalNegInward P)) :
    let res := evalRhoVarFloorDI spec b
    (res.1 = true → False) ∧
    (res.1 = false → res.2.toReal ≤ (spec.n : ℝ) * Mixture.signNoiseBudget P) := by
  dsimp only
  generalize hres : evalRhoVarFloorDI spec b = res
  have hnoop : res = (false, b.lamL) →
      (res.1 = true → False) ∧
      (res.1 = false → res.2.toReal ≤ (spec.n : ℝ) * Mixture.signNoiseBudget P) := by
    rintro rfl
    exact ⟨by simp, fun _ => hb_mem.2.1.1⟩
  have hP := hyp.std
  unfold evalRhoVarFloorDI at hres
  dsimp only at hres
  set uL := uShiftToSRat b.uShiftL
  set uU := uShiftToSRat b.uShiftU
  set box5 : Box5 :=
    { pL := b.pL, pU := b.pU, lamL := b.lamL, lamU := b.lamU,
      alL := b.alL, alU := b.alU, uL := uL, uU := uU, a0L := b.a0L, a0U := b.a0U }
  by_cases hg0 : (spec.valid && box5.validGen &&
      URat.leVal spec.pL b.pL && URat.leVal b.pU spec.pU &&
      URat.leVal b.lamU spec.lamMax && URat.leVal b.a0U spec.d0) = true
  · simp only [hg0, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hres
    simp only [Bool.and_eq_true, and_assoc] at hg0
    rcases hg0 with ⟨hspec_val, hb_val, _, _, _, _⟩
    obtain ⟨hn2, _, _, _, _, _, _, _, _,
            _, _, _, _, _,
            hrhoLo_pos, hrhoLo_v, _, _, _, _,
            _, _, _, _, ho0_pos, ho0_v, ho1_pos, ho1_v,
            _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := finite_spec_valid_props hspec_val
    obtain ⟨_, hpLv, hpUv, hpLU, hpU99, _, hlamUv, _, halLv, halUv, hal0, _, halU1,
            _, _, _, _, _, _, _, _⟩ := box5_validGen_props hb_val
    rcases hb_mem with ⟨hp_box, hlam_box, hα_box, _, _⟩
    set one := DInterval.ofNat 1
    set plI := DInterval.ofURat b.pL
    set puI := DInterval.ofURat b.pU
    set vLeft := DInterval.mul plI (DInterval.sub one plI)
    set vRight := DInterval.mul puI (DInterval.sub one puI)
    set vlI : DInterval := ⟨SInt.min vLeft.lo vRight.lo, SInt.min vLeft.hi vRight.hi⟩
    set hiI := DInterval.ofURat b.lamU
    set o0S := (DInterval.ofURat spec.outer0).hi
    set o1S := (DInterval.ofURat spec.outer1).hi
    set rlI := DInterval.ofURat spec.rhoLo
    by_cases hvl_pg : vlI.posGuard = true
    · rw [hvl_pg] at hres; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hres
      set vlLo : DInterval := ⟨vlI.lo, vlI.lo⟩
      cases hsrVl : DInterval.sqrtChecked vlLo with
      | none => rw [hsrVl] at hres; exact hnoop hres.symm
      | some srVl =>
        rw [hsrVl] at hres
        dsimp only at hres
        set srVlLo : DInterval := ⟨srVl.lo, srVl.lo⟩
        set rlLo : DInterval := ⟨rlI.lo, rlI.lo⟩
        by_cases hsrVl_pg : srVlLo.posGuard = true
        · rw [hsrVl_pg] at hres; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hres
          set half3RlT := DInterval.divNat (DInterval.mulNat 3 (DInterval.mul rlLo srVlLo)) 2
          set monoLhs := (DInterval.add half3RlT (DInterval.mulNat 4 vlLo)).lo
          by_cases hmono_b : SInt.ble one.hi monoLhs = true
          · rw [hmono_b] at hres; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hres
            set aLo := (DInterval.sub (DInterval.mul rlLo (DInterval.mul vlLo srVlLo))
              (DInterval.mul vlLo (DInterval.sub one (DInterval.mulNat 2 vlLo)))).lo
            by_cases haLo_b : SInt.blt SInt.zero aLo = true
            · rw [haLo_b] at hres; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hres
              -- Derive the core real inequality `aLo.toReal ≤ BHi.toReal * s`:
              obtain ⟨_, _, hvlI, _, _, hv_all⟩ := variance_bounds1011_sound hpLv hpUv hpLU hpU99
              set p := (P (Ioi (0 : ℝ)) : ℝ)
              set q := 1 - p
              set v := p * q
              set s := Mixture.signNoiseBudget P
              set s0 := ∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P
              set s1 := ∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P
              set m0 := ∫ x : ℝ, x ^ 3 ∂Mixture.negativeSignNoise P
              set m1 := ∫ x : ℝ, x ^ 3 ∂Mixture.positiveSignNoise P
              have hs_nn : 0 ≤ s := Mixture.signNoiseBudget_nonneg P
              have hp_ioo := hP.real_positive_weight_mem_Ioo
              have hp_coe : p = (P : Measure ℝ).real (Ioi (0 : ℝ)) := by
                simp [p, measureReal_def, ← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
              rw [← hp_coe] at hp_ioo
              have hq_pos : 0 < q := by dsimp [q]; linarith [hp_ioo.2]
              have hα_unit : α ∈ Icc (0 : ℝ) 1 := ⟨hal0.trans hα_box.1, hα_box.2.trans halU1⟩
              -- Outer cubic bounds `-m0 ≤ o0S.toReal * s0`, `m1 ≤ o1S.toReal * s1`:
              obtain ⟨g, _, _, hcanon, ha0_nn, ha1_nn, _, _, hB0, hB1, _, _⟩ :=
                finite_canonical_inward_props hyp
              have ho0_m := DInterval.mem_ofURat ho0_v
              have ho1_m := DInterval.mem_ofURat ho1_v
              have ho0_pos_r : 0 < o0S.toReal :=
                (URat.toReal_pos_of_pos ho0_pos).trans_le ho0_m.2
              have ho1_pos_r : 0 < o1S.toReal :=
                (URat.toReal_pos_of_pos ho1_pos).trans_le ho1_m.2
              have hbdd0 : ∀ᵐ x ∂Mixture.negativeSignNoise P, -o0S.toReal ≤ x ∧ x ≤ canonicalNegInward P := by
                filter_upwards [hyp.outer_bounds.1, hB0] with x hx1 hx2
                exact ⟨by linarith [ho0_m.2], hx2⟩
              have hbdd1 : ∀ᵐ x ∂Mixture.positiveSignNoise P, -posNormInward P g.right ≤ x ∧ x ≤ o1S.toReal := by
                filter_upwards [hB1, hyp.outer_bounds.2] with x hx1 hx2
                exact ⟨hx1, hx2.trans ho1_m.2⟩
              have hm0_hi := (bounded_centered_measure_moments _ (Mixture.signNoises_centered hP).1
                ho0_pos_r.le ha0_nn hbdd0).2.2.2.2.2.2.2.2.1 ho0_pos_r
              have hm1_hi := (bounded_centered_measure_moments _ (Mixture.signNoises_centered hP).2
                ha1_nn ho1_pos_r.le hbdd1).2.2.2.2.1 ho1_pos_r
              have hm0_lin : -q * m0 ≤ o0S.toReal * ((1 - α) * s) := by
                have h1 : -m0 ≤ o0S.toReal * s0 :=
                  hm0_hi.trans (by have := div_nonneg (sq_nonneg s0) ho0_pos_r.le; linarith)
                have h2 := mul_le_mul_of_nonneg_left h1 hq_pos.le
                have hqs0 : q * (o0S.toReal * s0) = o0S.toReal * ((1 - p) * s0) := by dsimp [q]; ring
                rw [← hα0]; linarith only [h2, hqs0]
              have hm1_lin : p * m1 ≤ o1S.toReal * (α * s) := by
                have h1 : m1 ≤ o1S.toReal * s1 :=
                  hm1_hi.trans (by have := div_nonneg (sq_nonneg s1) ho1_pos_r.le; linarith)
                have h2 := mul_le_mul_of_nonneg_left h1 hp_ioo.1.le
                have hps1 : p * (o1S.toReal * s1) = o1S.toReal * (p * s1) := by ring
                rw [← hα1]; linarith only [h2, hps1]
              have hvs_eq_var : v + s = (signScaleH P) ^ 2 := by
                rw [signScaleH_sq_eq hP]; unfold Mixture.signTotalVariance
                have hw : (P (Ioi (0 : ℝ))ᶜ : ℝ) + p = 1 := by
                  dsimp [p]; exact_mod_cast Mixture.partition_masses_add P (Ioi 0) measurableSet_Ioi
                dsimp [v, q]; rw [show (P (Ioi (0 : ℝ))ᶜ : ℝ) = 1 - p by linarith only [hw]]
              have hh3_eq : (v + s) ^ (3 / 2 : ℝ) = (signScaleH P) ^ 3 := by
                rw [hvs_eq_var, rpow_three_halves_eq_mul_sqrt (sq_nonneg _),
                    Real.sqrt_sq (signScaleH_pos hP).le]
                ring
              have hrho_id := rho_mul_signScaleH_cube_eq hP
              dsimp only at hrho_id
              have h3vs : 3 * v * (s0 + s1) = (3 * p * (1 - α) + 3 * (1 - p) * α) * s := by
                have h1 : 3 * v * (s0 + s1) = 3 * p * ((1 - p) * s0) + 3 * (1 - p) * (p * s1) := by
                  dsimp [v, q]; ring
                rw [h1, hα0, hα1]; ring
              have hrho_upper : thirdAbsoluteMoment P * (v + s) ^ (3 / 2 : ℝ) ≤
                  v * (1 - 2 * v) +
                    ((3 * p + o0S.toReal) * (1 - α) + (3 * (1 - p) + o1S.toReal) * α) * s := by
                rw [hh3_eq, hrho_id]
                linarith only [h3vs, hm0_lin, hm1_lin,
                  show (3 * p * (1 - α) + 3 * (1 - p) * α) * s + o0S.toReal * ((1 - α) * s) +
                      o1S.toReal * (α * s) =
                    ((3 * p + o0S.toReal) * (1 - α) + (3 * (1 - p) + o1S.toReal) * α) * s by ring]
              -- Lower bound on `thirdAbsoluteMoment P * (v + s)^{3/2}`:
              have hrlI := DInterval.mem_ofURat hrhoLo_v
              have hrl_lo_nn : 0 ≤ rlI.lo.toReal := (nonnegDI_ofURat spec.rhoLo).lo_nonneg
              have hrl_le_rho : rlI.lo.toReal ≤ thirdAbsoluteMoment P := hrlI.1.trans hyp.rho_lo
              have hv_bounds := hv_all p hp_box
              have hv0_pos : 0 < vlI.lo.toReal := (DInterval.posGuard_iff vlI).mp hvl_pg
              have hv0_le_v : vlI.lo.toReal ≤ v := hvlI.1.trans hv_bounds.1
              have hv_pos : 0 < v := hv0_pos.trans_le hv0_le_v
              have hsrVl_m := DInterval.mem_sqrtChecked hsrVl (pt1011_mem vlI.lo)
              have ht_pos : 0 < srVl.lo.toReal := (DInterval.posGuard_iff srVlLo).mp hsrVl_pg
              have ht_le_sqv0 : srVl.lo.toReal ≤ Real.sqrt vlI.lo.toReal := hsrVl_m.1
              have ht_le_sqv : srVl.lo.toReal ≤ Real.sqrt v :=
                ht_le_sqv0.trans (Real.sqrt_le_sqrt hv0_le_v)
              have hrho_lower : rlI.lo.toReal * (v * Real.sqrt v) +
                  (3 / 2 : ℝ) * rlI.lo.toReal * srVl.lo.toReal * s ≤
                  thirdAbsoluteMoment P * (v + s) ^ (3 / 2 : ℝ) := by
                have htay := mul_le_mul_of_nonneg_left (taylor_lin_le_rpow_three_halves hv_pos.le hs_nn) hrl_lo_nn
                have hrho_m := mul_le_mul_of_nonneg_right hrl_le_rho
                  (Real.rpow_nonneg (add_nonneg hv_pos.le hs_nn) (3 / 2 : ℝ))
                have hts : (3 / 2 : ℝ) * rlI.lo.toReal * srVl.lo.toReal * s ≤
                    rlI.lo.toReal * ((3 / 2 : ℝ) * Real.sqrt v * s) := by
                  have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht_le_sqv hs_nn)
                    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2) hrl_lo_nn)
                  linarith only [this]
                linarith only [htay, hrho_m, hts,
                  show rlI.lo.toReal * (v * Real.sqrt v + (3 / 2 : ℝ) * Real.sqrt v * s) =
                    rlI.lo.toReal * (v * Real.sqrt v) + rlI.lo.toReal * ((3 / 2 : ℝ) * Real.sqrt v * s) by ring]
              -- Monotonicity of `A(v) = rlI.lo * v * √v - v + 2 v^2` from `v0 = vlI.lo` to `v`:
              have hhalf_m := DInterval.mem_divNat
                (DInterval.mem_mulNat 3 (DInterval.mem_mul (pt1011_mem rlI.lo) (pt1011_mem srVl.lo)))
                (by decide : 1 ≤ 2)
              rw [Nat.cast_ofNat, Nat.cast_ofNat] at hhalf_m
              have hmono_r : 1 ≤ (3 / 2 : ℝ) * rlI.lo.toReal * srVl.lo.toReal + 4 * vlI.lo.toReal := by
                have h1 : (1 : ℝ) ≤ monoLhs.toReal := by
                  have hb := (SInt.ble_iff_toReal_le one.hi monoLhs).mp hmono_b
                  rwa [DInterval.toReal_ofNat_hi, Nat.cast_one] at hb
                have hm := DInterval.mem_add hhalf_m (DInterval.mem_mulNat 4 (pt1011_mem vlI.lo))
                rw [Nat.cast_ofNat] at hm
                linarith only [h1, hm.1]
              have hA_mono : rlI.lo.toReal * (vlI.lo.toReal * srVl.lo.toReal) -
                  vlI.lo.toReal * (1 - 2 * vlI.lo.toReal) ≤
                  rlI.lo.toReal * (v * Real.sqrt v) - v * (1 - 2 * v) :=
                rhoVar_A_mono hrl_lo_nn hv0_pos.le hv_pos.le hv0_le_v ht_pos.le ht_le_sqv0 hmono_r
              have haLo_le : aLo.toReal ≤ rlI.lo.toReal * (v * Real.sqrt v) - v * (1 - 2 * v) := by
                have hm := DInterval.mem_sub
                  (DInterval.mem_mul (pt1011_mem rlI.lo)
                    (DInterval.mem_mul (pt1011_mem vlI.lo) (pt1011_mem srVl.lo)))
                  (DInterval.mem_mul (pt1011_mem vlI.lo)
                    (DInterval.mem_sub (DInterval.mem_ofNat 1)
                      (DInterval.mem_mulNat 2 (pt1011_mem vlI.lo))))
                rw [Nat.cast_one, Nat.cast_ofNat] at hm
                exact hm.1.trans hA_mono
              have haLo_pos : 0 < aLo.toReal := by
                have := (SInt.blt_iff_toReal_lt SInt.zero aLo).mp haLo_b
                rwa [SInt.toReal_zero] at this
              -- Upper bound `BHi` on linear slope in `s`:
              set alI := DInterval.ofURat b.alL
              set ahI := DInterval.ofURat b.alU
              set linHi := SInt.max
                (SInt.max (evalRhoVarCornerHiDI plI alI o0S o1S)
                          (evalRhoVarCornerHiDI plI ahI o0S o1S))
                (SInt.max (evalRhoVarCornerHiDI puI alI o0S o1S)
                          (evalRhoVarCornerHiDI puI ahI o0S o1S))
              set BHi := (DInterval.sub ⟨linHi, linHi⟩ half3RlT).hi
              have hlinHi_ge : (3 * p + o0S.toReal) * (1 - α) + (3 * (1 - p) + o1S.toReal) * α ≤
                  linHi.toReal := by
                have hplI := DInterval.mem_ofURat hpLv
                have hpuI := DInterval.mem_ofURat hpUv
                have halI := DInterval.mem_ofURat halLv
                have hahI := DInterval.mem_ofURat halUv
                have hc00 := evalRhoVarCornerHiDI_sound (o0S := o0S) (o1S := o1S) hplI halI
                have hc01 := evalRhoVarCornerHiDI_sound (o0S := o0S) (o1S := o1S) hplI hahI
                have hc10 := evalRhoVarCornerHiDI_sound (o0S := o0S) (o1S := o1S) hpuI halI
                have hc11 := evalRhoVarCornerHiDI_sound (o0S := o0S) (o1S := o1S) hpuI hahI
                have h4 := rhoVar_bilinear_le_corners (o0 := o0S.toReal) (o1 := o1S.toReal) hp_box hα_box
                dsimp only at h4
                refine h4.trans ?_
                dsimp [linHi]; simp only [SInt.toReal_max]
                exact max_le_max (max_le_max hc00 hc01) (max_le_max hc10 hc11)
              have hBHi_ge : ((3 * p + o0S.toReal) * (1 - α) + (3 * (1 - p) + o1S.toReal) * α) -
                  (3 / 2 : ℝ) * rlI.lo.toReal * srVl.lo.toReal ≤ BHi.toReal := by
                have hm := DInterval.mem_sub (pt1011_mem linHi) hhalf_m
                linarith only [hm.2, hlinHi_ge]
              have haLo_le_Bs : aLo.toReal ≤ BHi.toReal * s := by
                have h1 := mul_le_mul_of_nonneg_right hBHi_ge hs_nn
                linarith only [haLo_le, hrho_lower, hrho_upper, h1]
              by_cases hB_np : SInt.ble BHi SInt.zero = true
              · simp only [hB_np, ↓reduceIte] at hres; subst hres
                have hB_le0 : BHi.toReal ≤ 0 := by
                  have := (SInt.ble_iff_toReal_le BHi SInt.zero).mp hB_np
                  rwa [SInt.toReal_zero] at this
                have hBs_np : BHi.toReal * s ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hB_le0 hs_nn
                exact ⟨fun _ => by linarith only [haLo_pos, haLo_le_Bs, hBs_np], by simp⟩
              · simp only [hB_np, Bool.false_eq_true, ↓reduceIte] at hres
                set bPt : DInterval := ⟨BHi, BHi⟩
                by_cases hb_pg : bPt.posGuard = true
                · rw [hb_pg] at hres; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hres
                  set flS := (DInterval.mulNat spec.n (DInterval.divPos ⟨aLo, aLo⟩ bPt)).lo
                  have hB_pos : 0 < BHi.toReal := (DInterval.posGuard_iff bPt).mp hb_pg
                  have hflS_le_lam : flS.toReal ≤ (spec.n : ℝ) * s := by
                    have hm := DInterval.mem_mulNat spec.n
                      (DInterval.mem_divPos hb_pg (pt1011_mem aLo) (pt1011_mem BHi))
                    have hdiv_le : aLo.toReal / BHi.toReal ≤ s :=
                      (div_le_iff₀ hB_pos).mpr (by linarith only [haLo_le_Bs])
                    exact hm.1.trans (mul_le_mul_of_nonneg_left hdiv_le (Nat.cast_nonneg _))
                  have hhiI := DInterval.mem_ofURat hlamUv
                  by_cases hhi_lt : SInt.blt hiI.hi flS = true
                  · simp only [hhi_lt, ↓reduceIte] at hres; subst hres
                    have hlt := (SInt.blt_iff_toReal_lt hiI.hi flS).mp hhi_lt
                    exact ⟨fun _ => by linarith only [hlam_box.2, hhiI.2, hflS_le_lam, hlt], by simp⟩
                  · simp only [hhi_lt, Bool.false_eq_true, ↓reduceIte] at hres
                    by_cases hneg_or : (flS.neg || hiI.lo.neg) = true
                    · simp only [hneg_or, ↓reduceIte] at hres; exact hnoop hres.symm
                    · simp only [hneg_or, Bool.false_eq_true, ↓reduceIte] at hres
                      simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hneg_or
                      rcases hneg_or with ⟨hfl_neg, _⟩
                      set flMag := Nat.min flS.mag hiI.lo.mag
                      set flU : URat := ⟨flMag, prawitzGridScale⟩
                      have hflU_le_flS : flU.toReal ≤ flS.toReal := by
                        have hle_m : flMag ≤ flS.mag := Nat.min_le_left _ _
                        unfold URat.toReal SInt.toReal SInt.toInt
                        dsimp [flU]; rw [hfl_neg]
                        simp only [Bool.false_eq_true, ↓reduceIte, Int.cast_natCast]
                        exact div_le_div_of_nonneg_right (by exact_mod_cast hle_m) prawitzGridScale_pos.le
                      subst hres
                      refine ⟨by simp, fun _ => ?_⟩
                      dsimp only
                      split_ifs
                      · exact hflU_le_flS.trans hflS_le_lam
                      · exact hlam_box.1
                · rw [Bool.not_eq_true] at hb_pg; rw [hb_pg] at hres
                  simp only [Bool.not_false, ↓reduceIte] at hres
                  exact hnoop hres.symm
            · rw [Bool.not_eq_true] at haLo_b; rw [haLo_b] at hres
              simp only [Bool.not_false, ↓reduceIte] at hres
              exact hnoop hres.symm
          · rw [Bool.not_eq_true] at hmono_b; rw [hmono_b] at hres
            simp only [Bool.not_false, ↓reduceIte] at hres
            exact hnoop hres.symm
        · rw [Bool.not_eq_true] at hsrVl_pg; rw [hsrVl_pg] at hres
          simp only [Bool.not_false, ↓reduceIte] at hres
          exact hnoop hres.symm
    · rw [Bool.not_eq_true] at hvl_pg; rw [hvl_pg] at hres
      simp only [Bool.not_false, ↓reduceIte] at hres
      exact hnoop hres.symm
  · rw [Bool.not_eq_true] at hg0; simp only [hg0, Bool.not_false, ↓reduceIte] at hres
    exact hnoop hres.symm

/-! ## 4. Equivalence & End-to-End Soundness of `checkSlimCountForest1011Fast` -/

private theorem ownMgfUpperListNDIF_eq1011 (ownZs : List Nat) (n k : Nat)
    (hiI qLo plLo o0 a1 alI ahI uhI : DInterval) :
    ownMgfUpperListNDIF ownZs n k hiI qLo plLo o0 a1 alI ahI uhI =
      ownMgfUpperListNDI ownZs n k hiI qLo plLo o0 a1 alI ahI uhI := by
  unfold ownMgfUpperListNDIF ownMgfUpperListNDI
  simp only [ownMgfUpperNLoopDIF_eq]

private theorem incomingLoopSelNDIF_eq1011 {expTbl : List (Option DInterval)}
    {pCache : ProbSlabCache} (hexp : ExpNegTblValid expTbl) (hpc : pCache.Valid)
    (n k : Nat) (pl pu : URat)
    (pI lamI alI ahI alphaI ulI uhI s0I s1I nV : DInterval)
    (selProds : Nat → List IncMgfProd) (rem : Nat) :
    ∀ j : Nat,
      incomingLoopSelNDIF expTbl pCache n k pl pu pI lamI alI ahI alphaI ulI uhI s0I s1I nV
          (fun idx => (selProds idx).map (mkPrepMgfProd n alI ahI)) rem j =
        incomingLoopSelNDI n k pl pu pI lamI alI ahI alphaI ulI uhI s0I s1I nV selProds rem j := by
  induction rem with
  | zero => intro _; rfl
  | succ rem' ih =>
    intro j
    unfold incomingLoopSelNDIF incomingLoopSelNDI
    simp only [forceCountSInt_eq, forceCountDI_eq, forceCountNat_eq, id_eq,
      forceOptSInt_eq, sqrtCheckedF_eq, evalIncMgfNCandsF_eq hexp, ih, getMassBoundsCached_eq hpc]
    convert rfl

private theorem incomingPerCountSlimNDIF_eq1011 {expTbl : List (Option DInterval)}
    {pCache : ProbSlabCache} (hexp : ExpNegTblValid expTbl) (hpc : pCache.Valid)
    (incZs : List Nat) (mgfHorizon : Nat) (n k : Nat) (pl pu : URat)
    (plI puI pI loI hiI lamI alI ahI alphaI ulI uhI s0I s1I o0 a1 nVl nVh : DInterval) :
    incomingPerCountSlimNDIF incZs mgfHorizon phi0DI expTbl pCache n k pl pu
        plI puI pI loI hiI lamI alI ahI alphaI ulI uhI s0I s1I o0 a1 nVl nVh =
      incomingPerCountSlimNDI incZs mgfHorizon n k pl pu
        plI puI pI loI hiI lamI alI ahI alphaI ulI uhI s0I s1I o0 a1 nVl nVh := by
  unfold incomingPerCountSlimNDIF incomingPerCountSlimNDI
  rw [forceCountDI_eq]
  dsimp only
  cases ({ lo := nVl.lo, hi := nVh.hi } : DInterval).posGuard && o0.posGuard && SInt.ble SInt.zero a1.lo with
  | false => rfl
  | true =>
    simp only [↓reduceIte]
    rw [buildIncProductsNDIF_eq]
    cases buildIncProductsNDI n hiI (DInterval.sub (DInterval.ofNat 1) ⟨puI.hi, puI.hi⟩)
        ⟨plI.lo, plI.lo⟩ o0 a1 ulI uhI incZs with
    | none => rfl
    | some prods =>
      dsimp only
      rw [prepMgfProdsCPS_eq]
      have hmap :
          (fun j => if Nat.ble (Nat.sub j k) mgfHorizon then prods.map (mkPrepMgfProd n alI ahI) else []) =
            (fun j => (if Nat.ble (Nat.sub j k) mgfHorizon then prods else []).map (mkPrepMgfProd n alI ahI)) := by
        funext j; split_ifs <;> rfl
      rw [hmap, incomingLoopSelNDIF_eq1011 hexp hpc]
      cases incomingLoopSelNDI n k pl pu pI lamI alI ahI alphaI ulI uhI s0I s1I
          ⟨nVl.lo, nVh.hi⟩ (fun j => if Nat.ble (Nat.sub j k) mgfHorizon then prods else [])
          (Nat.sub n k) (Nat.add k 1) with
      | none => rfl
      | some triple =>
        rcases triple with ⟨incR, incL, incLip⟩
        simp only [forceCountSInt_eq, forceCountDI_eq, sqrtCheckedF_eq, expNegNonnegCheckedF_eq]
        convert rfl

private theorem checkSlimLeafStage4DIF_eq1011 {expTbl : List (Option DInterval)}
    {pCache : ProbSlabCache} (hexp : ExpNegTblValid expTbl) (hpc : pCache.Valid)
    (ownZs incZs : List Nat) (mgfHorizon : Nat) (useCent : Bool)
    (spec : FiniteCountSpec) (k : Nat) (pL pU : URat) (mode : FiniteLeafMode)
    (pI vlLo vhHi loI hiI lamI alI ahI alphaI ulI uhI sI s0 s1 o0 o1 : DInterval)
    (a0lS a0S a1S o0S o1S dS dCapS h3Hi h3Lo rhoLoS c0uS c1uS : SInt) :
    checkSlimLeafStage4DIF ownZs incZs mgfHorizon useCent
        phi0DI (DInterval.sqrtChecked (DInterval.ofNat spec.n)) quarticKDI sigma10DI
        expTbl pCache spec k pL pU mode
        (DInterval.ofURat pL) (DInterval.ofURat pU) pI vlLo vhHi loI hiI lamI alI ahI alphaI ulI uhI sI s0 s1 o0 o1
        a0lS a0S a1S o0S o1S dS dCapS h3Hi h3Lo rhoLoS c0uS c1uS =
      checkSlimLeafStage4DI ownZs incZs mgfHorizon useCent spec k pL pU mode
        (DInterval.ofURat pL) (DInterval.ofURat pU) pI vlLo vhHi loI hiI lamI alI ahI alphaI ulI uhI sI s0 s1 o0 o1
        a0lS a0S a1S o0S o1S dS dCapS h3Hi h3Lo rhoLoS c0uS c1uS := by
  unfold checkSlimLeafStage4DIF checkSlimLeafStage4DI
  simp only [forceCountDI_eq, forceCountSInt_eq, forceOptSInt_eq,
    getMassBoundsCached_eq hpc, getCumHiCached_eq hpc,
    ownMgfUpperListNDIF_eq1011, incomingPerCountSlimNDIF_eq1011 hexp hpc, normalLowerAnyDIF_eq,
    centeredBinomGaussNDIF_eq hpc, checkFiniteLeafStage4ModeDIF_eq]
  convert rfl

private theorem checkSlimLeafStage3DIF_eq1011 {expTbl : List (Option DInterval)}
    {pCache : ProbSlabCache} (hexp : ExpNegTblValid expTbl) (hpc : pCache.Valid)
    (ownZs incZs : List Nat) (mgfHorizon : Nat) (useCent : Bool)
    (spec : FiniteCountSpec) (k : Nat) (b : Box5Shift) (cert : FiniteLeafCert)
    (pI vlI vhI loI hiI lamI alI ahI alphaI ulI uhI sI : DInterval)
    (srLo srHi dCapS : SInt) :
    checkSlimLeafStage3DIF ownZs incZs mgfHorizon useCent
        phi0DI (DInterval.sqrtChecked (DInterval.ofNat spec.n)) quarticKDI sigma10DI
        expTbl pCache spec k b cert
        (DInterval.ofURat b.pL) (DInterval.ofURat b.pU) pI vlI vhI loI hiI lamI alI ahI alphaI ulI uhI sI srLo srHi dCapS =
      checkSlimLeafStage3DI ownZs incZs mgfHorizon useCent spec k b cert
        (DInterval.ofURat b.pL) (DInterval.ofURat b.pU) pI vlI vhI loI hiI lamI alI ahI alphaI ulI uhI sI srLo srHi dCapS := by
  unfold checkSlimLeafStage3DIF checkSlimLeafStage3DI
  simp only [forceCountSInt_eq, forceCountDI_eq, forceOptDICPS_eq, sqrtCheckedF_eq, fastPowDI_eq,
    sharpGatesPosDIF_eq, sharpLowerPrepDIF_eq, applyMonoSharpCutsDIF_eq, applySharpCutsDIF_eq,
    boxSharpLowerPrepDIF_eq, boundedCubicLoDIF_eq, cubicUpperHiDIF_eq,
    checkSlimLeafStage4DIF_eq1011 hexp hpc]
  convert rfl

private theorem checkSlimLeafDIF_eq1011 {expTbl : List (Option DInterval)}
    {pCache : ProbSlabCache} (hexp : ExpNegTblValid expTbl) (hpc : pCache.Valid)
    (ownZs incZs : List Nat) (mgfHorizon : Nat) (useCent : Bool)
    (spec : FiniteCountSpec) (k : Nat) (b : Box5Shift) (cert : FiniteLeafCert) :
    checkSlimLeafDIF ownZs incZs mgfHorizon useCent
        phi0DI (DInterval.sqrtChecked (DInterval.ofNat spec.n)) quarticKDI sigma10DI
        expTbl pCache spec.valid spec k b cert =
      checkSlimLeafDI ownZs incZs mgfHorizon useCent spec k b cert := by
  unfold checkSlimLeafDIF checkSlimLeafDI
  simp only [forceCountDI_eq, forceCountSInt_eq, stage1ContractDIF_eq, sqrtCheckedF_eq,
    forceOptSInt_eq, checkSlimLeafStage3DIF_eq1011 hexp hpc]
  convert rfl

private theorem checkSlimTree1011AuxF_sound {spec : FiniteCountSpec}
    (hsv : spec.valid = true)
    {P : ProbabilityMeasure ℝ} {H : ℝ} (hyp : FiniteCountHyp spec P H)
    {k : Nat} {α u : ℝ}
    (hα0 : (1 - (P (Ioi (0 : ℝ)) : ℝ)) * (∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P) =
      (1 - α) * Mixture.signNoiseBudget P)
    (hα1 : (P (Ioi (0 : ℝ)) : ℝ) * (∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P) =
      α * Mixture.signNoiseBudget P)
    (hku : (spec.n : ℝ) * (P (Ioi (0 : ℝ)) : ℝ) + signScaleH P * H = (k : ℝ) + u)
    {expTbl : List (Option DInterval)} (hexp : ExpNegTblValid expTbl) :
    ∀ (tree : SlimCountTree1011) {curBox : Box5Shift} {pCache : ProbSlabCache},
      pCache.Valid →
      curBox.commonValid →
      curBox.mem (P (Ioi (0 : ℝ)) : ℝ) ((spec.n : ℝ) * Mixture.signNoiseBudget P)
        α u (canonicalNegInward P) →
      checkSlimTree1011AuxF phi0DI (DInterval.sqrtChecked (DInterval.ofNat spec.n))
        quarticKDI sigma10DI expTbl pCache true spec k curBox tree = true →
      Real.sqrt (spec.n : ℝ) / thirdAbsoluteMoment P *
        (rawSumCDF P spec.n H - gaussianCDF (H / Real.sqrt (spec.n : ℝ))) ≤ spec.scoreCap.toReal
  | .leafJointInward, curBox, _, _, _, hmem, htree => by
    unfold checkSlimTree1011AuxF at htree
    rw [forceCountBool_eq, id_eq, Bool.and_eq_true] at htree
    have hj : checkJointInwardEmptyDI spec curBox = true := by
      rw [← checkJointInwardEmptyDIF_eq, hsv]; exact htree.2
    exact False.elim (checkJointInwardEmptyDI_sound hyp hα0 hα1 hmem hj)
  | .leafRhoVariance, curBox, _, _, _, hmem, htree => by
    unfold checkSlimTree1011AuxF at htree
    rw [forceCountBool_eq, id_eq, Bool.and_eq_true] at htree
    have hrv : (evalRhoVarFloorDI spec curBox).1 = true := by
      rw [← evalRhoVarFloorDIF_eq, hsv]; exact htree.2
    exact False.elim ((evalRhoVarFloorDI_sound hyp hα0 hα1 hmem).1 hrv)
  | .leaf sc, curBox, pCache, hpc, _, hmem, htree => by
    unfold checkSlimTree1011AuxF at htree
    have hrv_eq : evalRhoVarFloorDIF true spec curBox = evalRhoVarFloorDI spec curBox := by
      rw [← hsv, evalRhoVarFloorDIF_eq]
    rw [hrv_eq] at htree
    have hrv_s := evalRhoVarFloorDI_sound hyp hα0 hα1 hmem
    dsimp only at hrv_s
    rcases hrv_val : evalRhoVarFloorDI spec curBox with ⟨isEmpty, lamLNew⟩
    rw [hrv_val] at htree hrv_s
    dsimp only at htree hrv_s
    cases isEmpty with
    | true => exact False.elim (hrv_s.1 rfl)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, forceURat_eq1011, forceCountBool_eq, id_eq] at htree
      have hleaf : checkSlimLeafDI sc.ownZs sc.incZs sc.mgfHorizon sc.useCent
          spec k { curBox with lamL := lamLNew } sc.cert = true := by
        rw [← checkSlimLeafDIF_eq1011 hexp hpc, hsv]; exact htree
      have hmem' : ({ curBox with lamL := lamLNew } : Box5Shift).mem
          (P (Ioi (0 : ℝ)) : ℝ) ((spec.n : ℝ) * Mixture.signNoiseBudget P)
          α u (canonicalNegInward P) :=
        ⟨hmem.1, ⟨hrv_s.2 rfl, hmem.2.1.2⟩, hmem.2.2⟩
      exact checkSlimLeafDI_sound hyp hα0 hα1 hku hmem' hleaf
  | .split axis left right, curBox, pCache, hpc, hcv, hmem, htree => by
    unfold checkSlimTree1011AuxF at htree
    rw [splitBox5ShiftMidF_eq] at htree
    cases hsp : splitBox5ShiftMid curBox axis with
    | none => rw [hsp] at htree; simp at htree
    | some pair =>
      rcases pair with ⟨lBox, rBox⟩
      rw [hsp] at htree; dsimp only at htree
      obtain ⟨hcvL, hcvR, hor⟩ := splitBox5ShiftMid_sound hcv hmem hsp
      cases hax : Nat.beq axis 0 with
      | false =>
        rw [hax] at htree
        simp only [Bool.false_eq_true, ↓reduceIte, forceCountBool_eq] at htree
        cases hokL : checkSlimTree1011AuxF phi0DI (DInterval.sqrtChecked (DInterval.ofNat spec.n))
            quarticKDI sigma10DI expTbl pCache true spec k lBox left with
        | false => rw [hokL] at htree; simp at htree
        | true =>
          rw [hokL] at htree; simp only [↓reduceIte] at htree
          rcases hor with hmemL | hmemR
          · exact checkSlimTree1011AuxF_sound hsv hyp hα0 hα1 hku hexp left hpc hcvL hmemL hokL
          · exact checkSlimTree1011AuxF_sound hsv hyp hα0 hα1 hku hexp right hpc hcvR hmemR htree
      | true =>
        rw [hax] at htree
        simp only [↓reduceIte, forceProbSlabCacheCPS_eq, forceCountBool_eq] at htree
        cases hokL : checkSlimTree1011AuxF phi0DI (DInterval.sqrtChecked (DInterval.ofNat spec.n))
            quarticKDI sigma10DI expTbl (buildProbSlabCache spec.n lBox.pL lBox.pU)
            true spec k lBox left with
        | false => rw [hokL] at htree; simp at htree
        | true =>
          rw [hokL] at htree; simp only [↓reduceIte] at htree
          rcases hor with hmemL | hmemR
          · exact checkSlimTree1011AuxF_sound hsv hyp hα0 hα1 hku hexp left
              (buildProbSlabCache_valid _ _ _) hcvL hmemL hokL
          · exact checkSlimTree1011AuxF_sound hsv hyp hα0 hα1 hku hexp right
              (buildProbSlabCache_valid _ _ _) hcvR hmemR htree

private theorem checkSlimRoots1011AuxF_sound (spec : FiniteCountSpec) (rootBox : Box5Shift)
    (expTbl : List (Option DInterval)) (rootCache : ProbSlabCache) :
    ∀ (idx : Nat) (roots : List SlimCountTree1011) (k : Nat),
      idx ≤ k → k ≤ spec.n →
      checkSlimRoots1011AuxF phi0DI (DInterval.sqrtChecked (DInterval.ofNat spec.n))
        quarticKDI sigma10DI expTbl rootCache true spec rootBox idx roots = true →
      ∃ t : SlimCountTree1011,
        checkSlimTree1011AuxF phi0DI (DInterval.sqrtChecked (DInterval.ofNat spec.n))
          quarticKDI sigma10DI expTbl rootCache true spec k rootBox t = true
  | idx, [], k, hge, hle, haux => by
    unfold checkSlimRoots1011AuxF at haux
    have heq := Nat.eq_of_beq_eq_true haux
    change idx = spec.n + 1 at heq
    omega
  | idx, t :: ts, k, hge, hle, haux => by
    unfold checkSlimRoots1011AuxF at haux
    have hble : Nat.ble idx spec.n = true := Nat.ble_eq_true_of_le (hge.trans hle)
    rw [hble] at haux
    simp only [↓reduceIte, forceCountBool_eq, forceCountNat_eq] at haux
    cases hok : checkSlimTree1011AuxF phi0DI (DInterval.sqrtChecked (DInterval.ofNat spec.n))
        quarticKDI sigma10DI expTbl rootCache true spec idx rootBox t with
    | false => rw [hok] at haux; simp at haux
    | true =>
      rw [hok] at haux; simp only [↓reduceIte] at haux
      rcases eq_or_lt_of_le hge with rfl | hlt
      · exact ⟨t, hok⟩
      · exact checkSlimRoots1011AuxF_sound spec rootBox expTbl rootCache (idx + 1) ts k hlt hle haux

/-- **End-to-end `≤ spec.scoreCap.toReal` soundness theorem for `checkSlimCountForest1011Fast`.** -/
theorem checkSlimCountForest1011Fast_sound {spec : FiniteCountSpec}
    {P : ProbabilityMeasure ℝ} {H : ℝ} (hyp : FiniteCountHyp spec P H)
    {roots : List SlimCountTree1011}
    (hforest : checkSlimCountForest1011Fast spec roots = true) :
    Real.sqrt (spec.n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P spec.n H - gaussianCDF (H / Real.sqrt (spec.n : ℝ))) ≤ spec.scoreCap.toReal := by
  unfold checkSlimCountForest1011Fast at hforest
  simp only [forceCountBool_eq, forceOptDICPS_eq, sqrtCheckedF_eq, forceProbSlabCacheCPS_eq,
    globalPhi0F_eq, globalQuarticKF_eq, globalSigma10F_eq] at hforest
  cases hsv : spec.valid with
  | false => rw [hsv] at hforest; simp at hforest
  | true =>
    rw [hsv] at hforest
    simp only [Bool.true_and, Bool.and_eq_true] at hforest
    rcases hforest with ⟨_, hroots⟩
    obtain ⟨hroot_cv, k, α, u, hk_le_n, hα0, hα1, hku, hroot_mem⟩ :=
      finite_rootBox_witness hsv hyp
    obtain ⟨t, ht_ok⟩ := checkSlimRoots1011AuxF_sound spec spec.rootBoxShift globalExpNegTbl
      (buildProbSlabCache spec.n spec.rootBoxShift.pL spec.rootBoxShift.pU) 0 roots k
      (Nat.zero_le k) hk_le_n hroots
    exact checkSlimTree1011AuxF_sound hsv hyp hα0 hα1 hku globalExpNegTbl_valid t
      (buildProbSlabCache_valid _ _ _) hroot_cv hroot_mem ht_ok

/-- **Strict `< esseenConstant` soundness theorem for `checkSlimCountForest1011Fast`.** -/
theorem checkSlimCountForest1011Fast_lt_esseenConstant {spec : FiniteCountSpec}
    {P : ProbabilityMeasure ℝ} {H : ℝ} (hyp : FiniteCountHyp spec P H)
    {roots : List SlimCountTree1011}
    (hcap_lt : URat.leVal spec.scoreCap ⟨409732183701, 1000000000000⟩ = true)
    (hforest : checkSlimCountForest1011Fast spec roots = true) :
    Real.sqrt (spec.n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P spec.n H - gaussianCDF (H / Real.sqrt (spec.n : ℝ))) < esseenConstant := by
  have hle := checkSlimCountForest1011Fast_sound hyp hforest
  have hspec_v : spec.valid = true := by
    unfold checkSlimCountForest1011Fast at hforest
    simp only [forceCountBool_eq] at hforest
    cases hsv : spec.valid
    · rw [hsv] at hforest; simp at hforest
    · rfl
  obtain ⟨_, _, hcap_v, _⟩ := finite_spec_valid_props hspec_v
  have hcap_le : spec.scoreCap.toReal ≤ (409732183701 / 1000000000000 : ℝ) :=
    (URat.toReal_le_of_leVal hcap_v rfl hcap_lt).trans_eq (by unfold URat.toReal; norm_num)
  exact (hle.trans hcap_le).trans_lt esseenConstant_gt_409732183701_div_1000000000000

/-! ## 5. Formal Corrupted-Witness Rejection Controls -/

def sampleBadSpec10 : FiniteCountSpec :=
  { sampleBadFiniteSpec with n := 10, pL := ⟨17, 50⟩, pU := ⟨35, 100⟩ }

/-- Malformed or unjustified `SlimCountTree1011` forests and leaf claims are rejected by the kernel:
1. Wrong root-list length (`10` instead of `11` at `n = 10`).
2. Mismatched `pL.den ≠ pU.den` (`50 ≠ 100`) rejected by `spec.valid`.
3. Unjustified `.leafJointInward` on unsplit feasible root box (`false`).
4. Unjustified `.leafRhoVariance` on unsplit feasible root box (`false`). -/
theorem checkSlimCountForest1011Fast_rejects_corrupted :
    ({ sampleBadFiniteSpec with n := 10 } : FiniteCountSpec).valid = true ∧
    checkSlimCountForest1011Fast { sampleBadFiniteSpec with n := 10 }
      (List.replicate 10 .leafJointInward) = false ∧
    sampleBadSpec10.valid = false ∧
    checkJointInwardEmptyDI { sampleBadFiniteSpec with n := 10 }
      ({ sampleBadFiniteSpec with n := 10 } : FiniteCountSpec).rootBoxShift = false ∧
    (evalRhoVarFloorDI { sampleBadFiniteSpec with n := 10 }
      ({ sampleBadFiniteSpec with n := 10 } : FiniteCountSpec).rootBoxShift).1 = false :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

end BerryEsseen.CompactCount10To11

end
