module

public import BerryEsseen.Certificates.Data.FiveToNineHighRowChecks
public import BerryEsseen.Probability.FiveToNineDefectAndFourier

/-!
# Real Soundness of High-Frequency & Low-Frequency Fourier Tables (`n = 5..9`)

Proves the real soundness theorems (`fiveToNineSqrt_bounds`, `compensatedRadialM4_le_seven_halves`,
`fiveToNineLGMCaps_sound`, `checkHighStripRow4_sound`) for the kernel-certified tables in
`FiveToNineHighDefs` and `Data.FiveToNineHighRowChecks` (`j:finite:numerical539`).
-/

@[expose] public section

namespace BerryEsseen

/-! ## 2. Real Soundness Theorems -/

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped Real

private theorem nat_div_def (a b : Nat) : Nat.div a b = a / b := rfl
private theorem nat_mul_def (a b : Nat) : Nat.mul a b = a * b := rfl
private theorem nat_add_def (a b : Nat) : Nat.add a b = a + b := rfl
private theorem nat_sub_def (a b : Nat) : Nat.sub a b = a - b := rfl

private theorem mem_zero_sint {s : SInt} {x : ℝ} (hx0 : 0 ≤ x) (h : x ≤ s.toReal) :
    (⟨SInt.zero, s⟩ : DInterval).mem x :=
  ⟨by simp [SInt.toReal_zero, hx0], h⟩

/-! ### 2.1 `√n`, `compensatedRadialM4`, and `lowGaussianMoment` Rational Bounds -/

theorem fiveToNineSqrt_bounds {n : Nat} (hn5 : 5 ≤ n) (hn9 : n ≤ 9) :
    (fiveToNineSqrtLo n).valid = true ∧ (fiveToNineSqrtHi n).valid = true ∧
      0 < (fiveToNineSqrtLo n).toReal ∧
      (fiveToNineSqrtLo n).toReal ≤ Real.sqrt (n : ℝ) ∧
      Real.sqrt (n : ℝ) ≤ (fiveToNineSqrtHi n).toReal := by
  interval_cases n <;> {
    unfold fiveToNineSqrtLo fiveToNineSqrtHi URat.toReal
    refine ⟨by decide, by decide, by norm_num, Real.le_sqrt_of_sq_le (by norm_num), ?_⟩
    exact (Real.sqrt_le_sqrt (by norm_num)).trans_eq (Real.sqrt_sq (by norm_num))
  }

theorem compensatedRadialM4_le_seven_halves {R ru : ℝ}
    (_hR0 : 0 ≤ R) (hR : R ≤ 5 / 2) (_hru0 : 0 ≤ ru) (hru : ru ≤ 6 / 5) :
    compensatedRadialM4 R ru ≤ 7 / 2 := by
  have h1 : compensatedRadialM4 R ru ≤ R * ru := min_le_left _ _
  have h2 : R * ru ≤ (5 / 2 : ℝ) * (6 / 5) :=
    mul_le_mul hR hru _hru0 (by norm_num)
  linarith only [h1, h2]

private def evenTaylor13Poly (j : ℕ) (a : ℝ) : ℝ :=
  (1 : ℝ) / (((j + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (j + 1)) -
  a / (1 * ((j + 3 : ℕ) : ℝ) * (2 : ℝ) ^ (j + 3)) +
  a ^ 2 / (2 * ((j + 5 : ℕ) : ℝ) * (2 : ℝ) ^ (j + 5)) -
  a ^ 3 / (6 * ((j + 7 : ℕ) : ℝ) * (2 : ℝ) ^ (j + 7)) +
  a ^ 4 / (24 * ((j + 9 : ℕ) : ℝ) * (2 : ℝ) ^ (j + 9)) -
  a ^ 5 / (120 * ((j + 11 : ℕ) : ℝ) * (2 : ℝ) ^ (j + 11)) +
  a ^ 6 / (720 * ((j + 13 : ℕ) : ℝ) * (2 : ℝ) ^ (j + 13)) -
  a ^ 7 / (5040 * ((j + 15 : ℕ) : ℝ) * (2 : ℝ) ^ (j + 15)) +
  a ^ 8 / (40320 * ((j + 17 : ℕ) : ℝ) * (2 : ℝ) ^ (j + 17)) -
  a ^ 9 / (362880 * ((j + 19 : ℕ) : ℝ) * (2 : ℝ) ^ (j + 19)) +
  a ^ 10 / (3628800 * ((j + 21 : ℕ) : ℝ) * (2 : ℝ) ^ (j + 21)) -
  a ^ 11 / (39916800 * ((j + 23 : ℕ) : ℝ) * (2 : ℝ) ^ (j + 23)) +
  a ^ 12 / (479001600 * ((j + 25 : ℕ) : ℝ) * (2 : ℝ) ^ (j + 25))

private theorem lowGaussianMoment_le_evenTaylor13 (j : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    lowGaussianMoment j a ≤ evenTaylor13Poly j a := by
  refine (lowGaussianMoment_le_even_taylor j 6 ha).trans_eq ?_
  unfold evenTaylor13Poly
  simp only [show 2 * 6 + 1 = 13 by rfl, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, zero_add]
  norm_num [Nat.factorial]
  ring

theorem fiveToNineLGMCaps_sound {n : Nat} (hn5 : 5 ≤ n) (hn9 : n ≤ 9) :
    let c := fiveToNineLGMCaps n
    c.lg2_nm1.valid = true ∧ c.lg4_nm1.valid = true ∧ c.lg6_n.valid = true ∧
      c.lg4_n.valid = true ∧ c.lg3_nm1.valid = true ∧ c.lg5_min.valid = true ∧
      lowGaussianMoment 2 (((n : ℝ) - 1) / 2) ≤ c.lg2_nm1.toReal ∧
      lowGaussianMoment 4 (((n : ℝ) - 1) / 2) ≤ c.lg4_nm1.toReal ∧
      lowGaussianMoment 6 ((n : ℝ) / 2) ≤ c.lg6_n.toReal ∧
      lowGaussianMoment 4 ((n : ℝ) / 2) ≤ c.lg4_n.toReal ∧
      lowGaussianMoment 3 (((n : ℝ) - 1) / 2) ≤ c.lg3_nm1.toReal ∧
      lowGaussianMoment 5 (((n : ℝ) - 2) * (45 - 7 / 2) / 96) ≤ c.lg5_min.toReal := by
  interval_cases n <;> {
    dsimp only [fiveToNineLGMCaps]
    refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
      (lowGaussianMoment_le_evenTaylor13 2 (by norm_num)).trans (by unfold evenTaylor13Poly URat.toReal; norm_num),
      (lowGaussianMoment_le_evenTaylor13 4 (by norm_num)).trans (by unfold evenTaylor13Poly URat.toReal; norm_num),
      (lowGaussianMoment_le_evenTaylor13 6 (by norm_num)).trans (by unfold evenTaylor13Poly URat.toReal; norm_num),
      (lowGaussianMoment_le_evenTaylor13 4 (by norm_num)).trans (by unfold evenTaylor13Poly URat.toReal; norm_num),
      (lowGaussianMoment_le_evenTaylor13 3 (by norm_num)).trans (by unfold evenTaylor13Poly URat.toReal; norm_num),
      (lowGaussianMoment_le_evenTaylor13 5 (by norm_num)).trans (by unfold evenTaylor13Poly URat.toReal; norm_num)⟩
  }

/-! ### 2.2 Soundness of `expNegEightChecked`, `profileQLoChecked`, and `computeStripParamsChecked` -/

theorem DInterval.mem_expNegEightChecked {x eI : DInterval} {u : ℝ}
    (h : DInterval.expNegEightChecked x = some eI) (hx : x.mem u) :
    eI.mem (Real.exp (-u)) := by
  unfold DInterval.expNegEightChecked at h
  obtain ⟨eq, hq, heI⟩ := Option.bind_eq_some_iff.mp h
  injection heI with heI'
  subst heI'
  have hdiv : (DInterval.divNat x 8).mem (u / 8) := by
    simpa using DInterval.mem_divNat hx (by decide : 1 ≤ 8)
  have h1 := DInterval.mem_expNegUnitChecked hq hdiv
  have h8 := DInterval.mem_sq (DInterval.mem_sq (DInterval.mem_sq h1))
  have hexp : (((Real.exp (-(u / 8)) ^ 2) ^ 2) ^ 2) = Real.exp (-u) := by
    rw [← pow_mul, ← pow_mul, ← Real.exp_nat_mul]
    exact congrArg Real.exp (by push_cast; ring)
  rwa [hexp] at h8

theorem profileQLoChecked_sound {a0I : DInterval} (ha0 : a0I.mem fourierProfileA0)
    {zHi qLo : SInt} {z : ℝ} (hz0 : 0 ≤ z) (hz_le : z ≤ zHi.toReal)
    (h : profileQLoChecked a0I zHi = some qLo) :
    0 ≤ qLo.toReal ∧ qLo.toReal ≤ fourierProfileQ z := by
  have hzHi0 : 0 ≤ zHi.toReal := hz0.trans hz_le
  have hanti : fourierProfileQ zHi.toReal ≤ fourierProfileQ z :=
    antitoneOn_fourierProfileQ hz0 hzHi0 hz_le
  unfold profileQLoChecked at h
  dsimp only at h
  cases h4 : SInt.ble zHi (DInterval.ofNat 4).lo with
  | true =>
    rw [h4] at h
    injection h with hq
    subst hq
    rw [SInt.toReal_maxZero]
    refine ⟨le_max_left 0 _, max_le (fourierProfileQ_nonneg z) ?_⟩
    have hle4 : zHi.toReal ≤ 4 := by
      have hb := (SInt.ble_iff_toReal_le zHi (DInterval.ofNat 4).lo).mp h4
      rwa [DInterval.toReal_ofNat_lo, Nat.cast_ofNat] at hb
    have hhalf : (DInterval.ofURat ⟨1, 2⟩).mem (1 / 2 : ℝ) := by
      have hm := DInterval.mem_ofURat (q := ⟨1, 2⟩) (by decide)
      unfold URat.toReal at hm; convert hm using 1; norm_num
    have hkap : (DInterval.ofURat ⟨62, 625⟩).mem fourierProfileKappa := by
      have hm := DInterval.mem_ofURat (q := ⟨62, 625⟩) (by decide)
      unfold URat.toReal fourierProfileKappa at *; exact hm
    have hmem := DInterval.mem_sub hhalf
      (DInterval.mem_mul hkap (⟨le_rfl, le_rfl⟩ : (⟨zHi, zHi⟩ : DInterval).mem zHi.toReal))
    rw [← fourierProfileQ_of_le_four hle4] at hmem
    exact hmem.1.trans hanti
  | false =>
    rw [h4] at h
    cases h2pi : SInt.ble zHi DInterval.twoPiLoVal with
    | true =>
      rw [h2pi] at h
      obtain ⟨⟨sI, cI⟩, hsc, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨hden, h⟩ := guard_cond_eq_some h
      injection h with hq
      subst hq
      rw [SInt.toReal_maxZero]
      refine ⟨le_max_left 0 _, max_le (fourierProfileQ_nonneg z) ?_⟩
      have hgt4 : 4 < zHi.toReal := by
        by_contra! hle
        have hb : SInt.ble zHi (DInterval.ofNat 4).lo = true :=
          (SInt.ble_iff_toReal_le _ _).mpr (by simpa [DInterval.toReal_ofNat_lo] using hle)
        rw [h4] at hb; cases hb
      have hle2pi : zHi.toReal ≤ 2 * Real.pi :=
        ((SInt.ble_iff_toReal_le _ _).mp h2pi).trans DInterval.twoPiLoVal_le_two_pi
      have hc := (DInterval.mem_sinCosChecked hsc (⟨le_rfl, le_rfl⟩ : (⟨zHi, zHi⟩ : DInterval).mem zHi.toReal)).2
      have hnum := DInterval.mem_mul ha0
        (DInterval.mem_sub (by simpa using DInterval.mem_ofNat 1) hc)
      have hsq := DInterval.mem_sq (⟨le_rfl, le_rfl⟩ : (⟨zHi, zHi⟩ : DInterval).mem zHi.toReal)
      have hdiv := DInterval.mem_divPos hden hnum hsq
      rw [← fourierProfileQ_eq_mid_on_Icc ⟨hgt4.le, hle2pi⟩] at hdiv
      exact hdiv.1.trans hanti
    | false =>
      rw [h2pi] at h
      injection h with hq
      subst hq
      exact ⟨by simp [SInt.toReal_zero], by simpa [SInt.toReal_zero] using fourierProfileQ_nonneg z⟩

theorem computeStripParamsChecked_sound {rl ru R : URat} {sp : StripParamsDI}
    (h : computeStripParamsChecked rl ru R = some sp) :
    1 ≤ rl.toReal ∧ rl.toReal ≤ ru.toReal ∧ 0 < R.toReal ∧
      sp.rSub1I.mem (ru.toReal - 1) ∧
      0 ≤ compensatedRadialM4 R.toReal ru.toReal ∧
      compensatedRadialM4 R.toReal ru.toReal ≤ sp.m4Hi.toReal ∧
      0 ≤ sp.m4Hi.toReal ∧
      0 ≤ compensatedRadialM5 R.toReal ru.toReal ∧
      compensatedRadialM5 R.toReal ru.toReal ≤ sp.m5Hi.toReal ∧
      0 ≤ sp.m5Hi.toReal ∧
      0 ≤ surrogateStripD R.toReal rl.toReal ru.toReal ∧
      surrogateStripD R.toReal rl.toReal ru.toReal ≤ sp.dHi.toReal ∧
      0 ≤ sp.dHi.toReal ∧
      0 ≤ compensatedSkewCapG ru.toReal (surrogateB ru.toReal) ∧
      compensatedSkewCapG ru.toReal (surrogateB ru.toReal) ≤ sp.gModHi.toReal ∧
      0 ≤ sp.gModHi.toReal := by
  unfold computeStripParamsChecked at h
  obtain ⟨hg, h⟩ := guard_cond_eq_some h
  simp only [Bool.and_eq_true] at hg
  rcases hg with ⟨⟨⟨⟨hrl_v, hru_v⟩, hR_p⟩, h1_rl⟩, hrl_ru⟩
  have hR_v : R.valid = true := R.valid_of_pos hR_p
  have h1_le_rl : 1 ≤ rl.toReal := by
    simpa [URat.toReal] using URat.toReal_le_of_leVal (by decide) hrl_v h1_rl
  have hrl_le_ru : rl.toReal ≤ ru.toReal := URat.toReal_le_of_leVal hrl_v hru_v hrl_ru
  have h1_le_ru : 1 ≤ ru.toReal := h1_le_rl.trans hrl_le_ru
  have hR_pos : 0 < R.toReal := R.toReal_pos_of_pos hR_p
  obtain ⟨hrph_pos, h⟩ := guard_cond_eq_some h
  obtain ⟨sqR8, hsqR8, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨sqL8, hsqL8, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨hR_le_sqL8, h⟩ := guard_cond_eq_some h
  injection h with hsp
  subst hsp
  have hlI := DInterval.mem_ofURat hrl_v
  have hrI := DInterval.mem_ofURat hru_v
  have hRI := DInterval.mem_ofURat hR_v
  have hrSub1_v : (⟨Nat.sub ru.num ru.den, ru.den⟩ : URat).valid = true := hru_v
  have hrSub1_eq : (⟨Nat.sub ru.num ru.den, ru.den⟩ : URat).toReal = ru.toReal - 1 := by
    have h1_v : (⟨1, 1⟩ : URat).valid = true := by decide
    have hle_nat : ru.den ≤ ru.num := by
      have hmul : 1 * ru.den ≤ ru.num * 1 :=
        Nat.le_of_ble_eq_true (by
          have h1ru : (1 : ℝ) ≤ ru.toReal := h1_le_ru
          unfold URat.toReal at h1ru
          have hd_pos := ru.den_pos_of_valid hru_v
          have hr_le : (ru.den : ℝ) ≤ (ru.num : ℝ) := (one_le_div hd_pos).mp h1ru
          have hn : ru.den ≤ ru.num := by exact_mod_cast hr_le
          exact Nat.ble_eq_true_of_le (by omega))
      omega
    unfold URat.toReal
    have hcast : ((Nat.sub ru.num ru.den : Nat) : ℝ) = (ru.num : ℝ) - (ru.den : ℝ) := by
      change ((ru.num - ru.den : Nat) : ℝ) = _; exact Nat.cast_sub hle_nat
    rw [hcast, sub_div, div_self (ru.den_pos_of_valid hru_v).ne']
  have hrSub1I : (DInterval.ofURat ⟨Nat.sub ru.num ru.den, ru.den⟩).mem (ru.toReal - 1) :=
    hrSub1_eq ▸ DInterval.mem_ofURat hrSub1_v
  have hrphI : (DInterval.add (DInterval.ofURat R) (DInterval.ofURat ⟨1, 2⟩)).mem (R.toReal + 1 / 2) :=
    DInterval.mem_add hRI (by simpa [URat.toReal] using DInterval.mem_ofURat (q := ⟨1, 2⟩) (by decide))
  -- M4 bounds:
  have hm4_nn : 0 ≤ compensatedRadialM4 R.toReal ru.toReal := by
    unfold compensatedRadialM4
    exact le_min (by positivity) (by
      have : 0 ≤ ru.toReal - 1 := by linarith only [h1_le_ru]
      positivity)
  have hm4a := (DInterval.mem_mul hRI hrI).2
  have hm4b_mem := DInterval.mem_add (by simpa using DInterval.mem_ofNat 1)
    (DInterval.mem_mul
      (DInterval.mem_divPos hrph_pos
        (DInterval.mem_sq (DInterval.mem_add hRI (by simpa using DInterval.mem_ofNat 1))) hrphI)
      hrSub1I)
  have hm4_le : compensatedRadialM4 R.toReal ru.toReal ≤
      (SInt.maxZero (SInt.min (DInterval.mul (DInterval.ofURat R) (DInterval.ofURat ru)).hi
        (DInterval.add (DInterval.ofNat 1)
          (DInterval.mul
            (DInterval.divPos (DInterval.sq (DInterval.add (DInterval.ofURat R) (DInterval.ofNat 1)))
              (DInterval.add (DInterval.ofURat R) (DInterval.ofURat ⟨1, 2⟩)))
            (DInterval.ofURat ⟨Nat.sub ru.num ru.den, ru.den⟩))).hi)).toReal := by
    rw [SInt.toReal_maxZero, SInt.toReal_min]
    exact (min_le_min hm4a hm4b_mem.2).trans (le_max_right 0 _)
  set m4Hi := SInt.maxZero (SInt.min (DInterval.mul (DInterval.ofURat R) (DInterval.ofURat ru)).hi
    (DInterval.add (DInterval.ofNat 1)
      (DInterval.mul
        (DInterval.divPos (DInterval.sq (DInterval.add (DInterval.ofURat R) (DInterval.ofNat 1)))
          (DInterval.add (DInterval.ofURat R) (DInterval.ofURat ⟨1, 2⟩)))
        (DInterval.ofURat ⟨Nat.sub ru.num ru.den, ru.den⟩))).hi)
  have hm4Hi_nn : 0 ≤ m4Hi.toReal := hm4_nn.trans hm4_le
  -- M5 bounds:
  have hm5_nn : 0 ≤ compensatedRadialM5 R.toReal ru.toReal := by
    unfold compensatedRadialM5
    exact le_min (mul_nonneg hR_pos.le hm4_nn) (by
      have : 0 ≤ ru.toReal - 1 := by linarith only [h1_le_ru]
      positivity)
  have hm4_box : (⟨SInt.zero, m4Hi⟩ : DInterval).mem (compensatedRadialM4 R.toReal ru.toReal) :=
    ⟨by simpa [SInt.toReal_zero] using hm4_nn, hm4_le⟩
  have hm5a := (DInterval.mem_mul hRI hm4_box).2
  have hpolyR :
      (DInterval.add
        (DInterval.add (DInterval.mul (DInterval.sq (DInterval.ofURat R)) (DInterval.ofURat R))
          (DInterval.mulNat 2 (DInterval.sq (DInterval.ofURat R))))
        (DInterval.add (DInterval.mulNat 3 (DInterval.ofURat R)) (DInterval.ofURat ⟨3, 2⟩))).mem
      (R.toReal ^ 3 + 2 * R.toReal ^ 2 + 3 * R.toReal + 3 / 2) := by
    have hr2 := DInterval.mem_sq hRI
    have hr3 : (DInterval.mul (DInterval.sq (DInterval.ofURat R)) (DInterval.ofURat R)).mem (R.toReal ^ 3) := by
      have : R.toReal ^ 3 = R.toReal ^ 2 * R.toReal := by ring
      rw [this]; exact DInterval.mem_mul hr2 hRI
    have h2r2 := DInterval.mem_mulNat 2 hr2
    have h3r := DInterval.mem_mulNat 3 hRI
    have h32 : (DInterval.ofURat ⟨3, 2⟩).mem (3 / 2 : ℝ) := by
      simpa [URat.toReal] using DInterval.mem_ofURat (q := ⟨3, 2⟩) (by decide)
    have hcomb := DInterval.mem_add (DInterval.mem_add hr3 h2r2) (DInterval.mem_add h3r h32)
    convert hcomb using 1; push_cast; ring
  have hm5b_mem := DInterval.mem_add (by simpa using DInterval.mem_ofNat 1)
    (DInterval.mem_mul (DInterval.mem_divPos hrph_pos hpolyR hrphI) hrSub1I)
  set m5Hi := SInt.maxZero (SInt.min (DInterval.mul (DInterval.ofURat R) ⟨SInt.zero, m4Hi⟩).hi
    (DInterval.add (DInterval.ofNat 1)
      (DInterval.mul
        (DInterval.divPos
          (DInterval.add
            (DInterval.add (DInterval.mul (DInterval.sq (DInterval.ofURat R)) (DInterval.ofURat R))
              (DInterval.mulNat 2 (DInterval.sq (DInterval.ofURat R))))
            (DInterval.add (DInterval.mulNat 3 (DInterval.ofURat R)) (DInterval.ofURat ⟨3, 2⟩)))
          (DInterval.add (DInterval.ofURat R) (DInterval.ofURat ⟨1, 2⟩)))
        (DInterval.ofURat ⟨Nat.sub ru.num ru.den, ru.den⟩))).hi)
  have hm5_le : compensatedRadialM5 R.toReal ru.toReal ≤ m5Hi.toReal := by
    dsimp only [m5Hi]
    rw [SInt.toReal_maxZero, SInt.toReal_min]
    exact (min_le_min hm5a hm5b_mem.2).trans (le_max_right 0 _)
  have hm5Hi_nn : 0 ≤ m5Hi.toReal := hm5_nn.trans hm5_le
  -- Surrogate B & D bounds:
  have hsqR8_mem := DInterval.mem_sqrtChecked hsqR8
    (DInterval.mem_add (DInterval.mem_sq hrI) (by simpa using DInterval.mem_ofNat 8))
  have hsqL8_mem := DInterval.mem_sqrtChecked hsqL8
    (DInterval.mem_add (DInterval.mem_sq hlI) (by simpa using DInterval.mem_ofNat 8))
  have hR_le_sqrtL8 : R.toReal ≤ Real.sqrt (rl.toReal ^ 2 + 8) :=
    hRI.2.trans (((SInt.ble_iff_toReal_le _ _).mp hR_le_sqL8).trans hsqL8_mem.1)
  have hmax_zero : max 0 (R.toReal - Real.sqrt (rl.toReal ^ 2 + 8)) = 0 :=
    max_eq_left (by linarith only [hR_le_sqrtL8])
  have hsurBL_mem : (DInterval.divNat (DInterval.sub sqL8 (DInterval.ofURat rl)) 2).mem
      (surrogateB rl.toReal) := by
    unfold surrogateB
    simpa using DInterval.mem_divNat (DInterval.mem_sub hsqL8_mem hlI) (by decide : 1 ≤ 2)
  have hsurBL_nn : 0 ≤ surrogateB rl.toReal := (surrogateB_pos rl.toReal).le
  have hD_eq : surrogateStripD R.toReal rl.toReal ru.toReal =
      ru.toReal + min 1 (surrogateB rl.toReal) := by
    unfold surrogateStripD
    rw [hmax_zero]
    ring_nf
  have hD_nn : 0 ≤ surrogateStripD R.toReal rl.toReal ru.toReal := by
    rw [hD_eq]
    exact add_nonneg (by linarith only [h1_le_ru]) (le_min zero_le_one hsurBL_nn)
  set surBLHi := (DInterval.divNat (DInterval.sub sqL8 (DInterval.ofURat rl)) 2).hi
  set dHi := (DInterval.add (DInterval.ofURat ru) ⟨SInt.zero, SInt.min (DInterval.ofNat 1).hi surBLHi⟩).hi
  have hmin_mem : (⟨SInt.zero, SInt.min (DInterval.ofNat 1).hi surBLHi⟩ : DInterval).mem
      (min 1 (surrogateB rl.toReal)) := by
    refine ⟨by simpa [SInt.toReal_zero] using le_min zero_le_one hsurBL_nn, ?_⟩
    rw [SInt.toReal_min, DInterval.toReal_ofNat_hi, Nat.cast_one]
    exact min_le_min le_rfl hsurBL_mem.2
  have hD_le : surrogateStripD R.toReal rl.toReal ru.toReal ≤ dHi.toReal := by
    rw [hD_eq]
    exact (DInterval.mem_add hrI hmin_mem).2
  have hdHi_nn : 0 ≤ dHi.toReal := hD_nn.trans hD_le
  -- G_mod bounds:
  have hsurBR_mem : (DInterval.divNat (DInterval.sub sqR8 (DInterval.ofURat ru)) 2).mem
      (surrogateB ru.toReal) := by
    unfold surrogateB
    simpa using DInterval.mem_divNat (DInterval.mem_sub hsqR8_mem hrI) (by decide : 1 ≤ 2)
  set zLo := SInt.maxZero (DInterval.divNat (DInterval.sub sqR8 (DInterval.ofURat ru)) 2).lo
  have hzLo_nn : 0 ≤ zLo.toReal := by rw [SInt.toReal_maxZero]; exact le_max_left 0 _
  have hzLo_le : zLo.toReal ≤ surrogateB ru.toReal := by
    rw [SInt.toReal_maxZero]
    exact max_le (surrogateB_pos ru.toReal).le hsurBR_mem.1
  have hgma : (ru.toReal - 1) * (ru.toReal + 5 / 3) ≤
      (DInterval.mul (DInterval.ofURat ⟨Nat.sub ru.num ru.den, ru.den⟩)
        (DInterval.add (DInterval.ofURat ru) (DInterval.ofURat ⟨5, 3⟩))).hi.toReal := by
    exact (DInterval.mem_mul hrSub1I
      (DInterval.mem_add hrI (by simpa [URat.toReal] using DInterval.mem_ofURat (q := ⟨5, 3⟩) (by decide)))).2
  have hgmb : ru.toReal ^ 2 - surrogateB ru.toReal ^ 2 ≤
      (DInterval.sub (DInterval.sq (DInterval.ofURat ru)) (DInterval.sq ⟨zLo, zLo⟩)).hi.toReal := by
    have hz_sq_le : zLo.toReal ^ 2 ≤ surrogateB ru.toReal ^ 2 :=
      pow_le_pow_left₀ hzLo_nn hzLo_le 2
    have hz_sq_lo := (DInterval.mem_sq (⟨le_rfl, le_rfl⟩ : (⟨zLo, zLo⟩ : DInterval).mem zLo.toReal)).1
    have hru_sq_hi := (DInterval.mem_sq hrI).2
    have hsub_hi : (DInterval.sub (DInterval.sq (DInterval.ofURat ru)) (DInterval.sq ⟨zLo, zLo⟩)).hi.toReal =
        (DInterval.sq (DInterval.ofURat ru)).hi.toReal - (DInterval.sq ⟨zLo, zLo⟩).lo.toReal := by
      simp [DInterval.sub, DInterval.add, DInterval.neg, sub_eq_add_neg]
    rw [hsub_hi]
    linarith only [hru_sq_hi, hz_sq_lo, hz_sq_le]
  have hgMod_nn : 0 ≤ compensatedSkewCapG ru.toReal (surrogateB ru.toReal) := by
    unfold compensatedSkewCapG
    refine le_min ?_ ?_
    · have : 0 ≤ ru.toReal - 1 := by linarith only [h1_le_ru]
      have : 0 ≤ ru.toReal + 5 / 3 := by linarith only [h1_le_ru]
      positivity
    · have hsur_le_1 : surrogateB ru.toReal ≤ 1 := by
        have hsur1 : surrogateB 1 = 1 := by
          unfold surrogateB
          have : (1 : ℝ) ^ 2 + 8 = 3 ^ 2 := by norm_num
          rw [this, Real.sqrt_sq (by norm_num)]
          norm_num
        rw [← hsur1]
        exact antitone_surrogateB h1_le_ru
      have hsur_sq : surrogateB ru.toReal ^ 2 ≤ ru.toReal ^ 2 :=
        pow_le_pow_left₀ (surrogateB_pos ru.toReal).le (hsur_le_1.trans h1_le_ru) 2
      linarith only [hsur_sq]
  set gModHi := SInt.maxZero (SInt.min
    (DInterval.mul (DInterval.ofURat ⟨Nat.sub ru.num ru.den, ru.den⟩)
      (DInterval.add (DInterval.ofURat ru) (DInterval.ofURat ⟨5, 3⟩))).hi
    (DInterval.sub (DInterval.sq (DInterval.ofURat ru)) (DInterval.sq ⟨zLo, zLo⟩)).hi)
  have hgMod_le : compensatedSkewCapG ru.toReal (surrogateB ru.toReal) ≤ gModHi.toReal := by
    dsimp only [gModHi]
    rw [SInt.toReal_maxZero, SInt.toReal_min]
    exact (min_le_min hgma hgmb).trans (le_max_right 0 _)
  exact ⟨h1_le_rl, hrl_le_ru, hR_pos, hrSub1I,
    hm4_nn, hm4_le, hm4Hi_nn, hm5_nn, hm5_le, hm5Hi_nn,
    hD_nn, hD_le, hdHi_nn, hgMod_nn, hgMod_le, hgMod_nn.trans hgMod_le⟩

/-! ### 2.3 Per-Bin MVT + Envelope Soundness (`evalBinShared`, `evalBinForSqrtG`, `evalTailForSqrtG`) -/

/-- Mesh endpoint `pts k = (2048 + 21 * k) / 4096` (`pts 0 = 1/2`, `pts 512 = 25/8`). -/
def highMeshPt (k : Nat) : ℝ :=
  (2048 + 21 * (k : ℝ)) / 4096

private theorem abs_le_mid_add_deriv_mul_rad {f f' : ℝ → ℝ} {a b m u rad Dmax : ℝ}
    (hu : u ∈ Icc a b) (hm : m ∈ Icc a b)
    (hdist : |u - m| ≤ rad) (hD_nn : 0 ≤ Dmax)
    (hderiv : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x)
    (hbound : ∀ x ∈ Icc a b, |f' x| ≤ Dmax) :
    |f u| ≤ |f m| + Dmax * rad := by
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := f) (f' := f') (s := Icc a b) (C := Dmax)
    (fun x hx => (hderiv x hx).hasDerivWithinAt)
    (fun x hx => by rw [Real.norm_eq_abs]; exact hbound x hx)
    (convex_Icc a b) hm hu
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
  calc
    |f u| ≤ |f m| + |f u - f m| := by
      have hid : f u = f m + (f u - f m) := by ring
      conv_lhs => rw [hid]
      exact abs_add_le _ _
    _ ≤ |f m| + Dmax * |u - m| := add_le_add le_rfl hmvt
    _ ≤ |f m| + Dmax * rad := add_le_add le_rfl (mul_le_mul_of_nonneg_left hdist hD_nn)

private theorem hasDerivAt_cos_sub_gauss (x : ℝ) :
    HasDerivAt (fun y : ℝ => Real.cos y - Real.exp (-y ^ 2 / 2))
      (-Real.sin x + x * Real.exp (-x ^ 2 / 2)) x := by
  have hexp_arg : HasDerivAt (fun y : ℝ => -y ^ 2 / 2) (-x) x := by
    convert (((hasDerivAt_id' x).pow 2).neg.div_const 2) using 1
    ring
  exact ((Real.hasDerivAt_cos x).sub (HasDerivAt.exp hexp_arg)).congr_deriv (by ring)

private theorem hasDerivAt_cos_add_cubic_sub_gauss (c x : ℝ) :
    HasDerivAt (fun y : ℝ => Real.cos y + c * y ^ 3 / 6 - Real.exp (-y ^ 2 / 2))
      ((-Real.sin x + x * Real.exp (-x ^ 2 / 2)) + c * x ^ 2 / 2) x := by
  have hcub : HasDerivAt (fun y : ℝ => c * y ^ 3 / 6) (c * x ^ 2 / 2) x := by
    convert ((((hasDerivAt_id' x).pow 3).const_mul c).div_const 6) using 1
    ring
  have hfn : (fun y : ℝ => Real.cos y + c * y ^ 3 / 6 - Real.exp (-y ^ 2 / 2)) =
      fun y : ℝ => (Real.cos y - Real.exp (-y ^ 2 / 2)) + c * y ^ 3 / 6 := by
    funext y; ring
  rw [hfn]
  exact (hasDerivAt_cos_sub_gauss x).add hcub

private theorem geomSumUpperAux_sound {muPt wPt : DInterval} {m W : ℝ}
    (hm : muPt.mem m) (hW : wPt.mem W) (n : Nat) :
    ∀ k : Nat, (∑ j ∈ Finset.range k, m ^ j * W ^ (n - 1 - j)) ≤
      (geomSumUpperAux muPt wPt n k).toReal := by
  intro k
  induction k with
  | zero => simp [geomSumUpperAux, SInt.toReal_zero]
  | succ j ih =>
    unfold geomSumUpperAux
    rw [Finset.sum_range_succ, SInt.toReal_add]
    have hterm := (DInterval.mem_mul (DInterval.mem_pow hm j)
      (DInterval.mem_pow hW (n - 1 - j))).2
    exact add_le_add ih (by simpa only [nat_sub_def] using hterm)

private structure UnivBinValid (k : Nat) (ub : UnivBinDI) : Prop where
  cI_mem : ∀ u ∈ Icc (highMeshPt k) (highMeshPt (k + 1)), ub.cI.mem (Real.cos u)
  cmSubGmI_mem : ub.cmSubGmI.mem
    (Real.cos ((highMeshPt k + highMeshPt (k + 1)) / 2) -
      Real.exp (-((highMeshPt k + highMeshPt (k + 1)) / 2) ^ 2 / 2))
  oneSubGu1_nn : 0 ≤ ub.oneSubGu1Hi.toReal
  oneSubGu1_le : ∀ u ∈ Ioc (highMeshPt k) (highMeshPt (k + 1)),
    1 - Real.exp (-u ^ 2 / 2) ≤ ub.oneSubGu1Hi.toReal
  d0I_mem : ∀ x ∈ Icc (highMeshPt k) (highMeshPt (k + 1)),
    ub.d0I.mem (-Real.sin x + x * Real.exp (-x ^ 2 / 2))
  au0_le : ∀ u ∈ Ioc (highMeshPt k) (highMeshPt (k + 1)),
    |Real.cos u - Real.exp (-u ^ 2 / 2)| ≤ ub.au0Hi.toReal
  uISq_mem : ∀ x ∈ Icc (highMeshPt k) (highMeshPt (k + 1)), ub.uISq.mem (x ^ 2)
  uI3_mem : ∀ u ∈ Icc (highMeshPt k) (highMeshPt (k + 1)), ub.uI3.mem (u ^ 3)
  um3_mem : ub.um3.mem (((highMeshPt k + highMeshPt (k + 1)) / 2) ^ 3)
  u0Sq_mem : ub.u0Sq.mem (highMeshPt k ^ 2)
  u1I_mem : ub.u1I.mem (highMeshPt (k + 1))
  u1Cube_nn : 0 ≤ ub.u1CubeHi.toReal
  u1Cube_le : ∀ u ∈ Ioc (highMeshPt k) (highMeshPt (k + 1)), u ^ 3 ≤ ub.u1CubeHi.toReal
  u1Pow4_mem : ub.u1Pow4.mem (highMeshPt (k + 1) ^ 4)
  u1Pow5_mem : ub.u1Pow5.mem (highMeshPt (k + 1) ^ 5)
  u1Pow6_mem : ub.u1Pow6.mem (highMeshPt (k + 1) ^ 6)
  gHi_nn : 0 ≤ ub.gHi.toReal
  gHi_le : ∀ u ∈ Ioc (highMeshPt k) (highMeshPt (k + 1)), Real.exp (-u ^ 2 / 2) ≤ ub.gHi.toReal
  wtHi_nn : 0 ≤ ub.wtHi.toReal
  wtHi_le : ((highMeshPt k ^ (-2 : ℤ) - highMeshPt (k + 1) ^ (-2 : ℤ)) / 2) ≤ ub.wtHi.toReal

private theorem evalUnivBin_sound {k : Nat} {ub : UnivBinDI}
    (hub : evalUnivBin k = some ub) : UnivBinValid k ub := by
  have hu0_pos : 0 < highMeshPt k := by unfold highMeshPt; positivity
  have hu0_lt_u1 : highMeshPt k < highMeshPt (k + 1) := by unfold highMeshPt; push_cast; linarith
  have hu0_le_u1 : highMeshPt k ≤ highMeshPt (k + 1) := hu0_lt_u1.le
  set um := (highMeshPt k + highMeshPt (k + 1)) / 2
  have hum_mem_Icc : um ∈ Icc (highMeshPt k) (highMeshPt (k + 1)) :=
    ⟨by dsimp [um]; linarith only [hu0_le_u1], by dsimp [um]; linarith only [hu0_le_u1]⟩
  have hu0_eq : (⟨2048 + 21 * k, 4096⟩ : URat).toReal = highMeshPt k := by
    unfold URat.toReal highMeshPt; push_cast; ring
  have hu1_eq : (⟨2048 + 21 * (k + 1), 4096⟩ : URat).toReal = highMeshPt (k + 1) := by
    unfold URat.toReal highMeshPt; push_cast; ring
  have hum_eq : (⟨4096 + 42 * k + 21, 8192⟩ : URat).toReal = um := by
    dsimp only [um]; unfold URat.toReal highMeshPt; push_cast; ring
  have hrad_eq : (⟨21, 8192⟩ : URat).toReal = (highMeshPt (k + 1) - highMeshPt k) / 2 := by
    unfold URat.toReal highMeshPt; push_cast; ring
  have hu0I_mem : (DInterval.ofURat ⟨2048 + 21 * k, 4096⟩).mem (highMeshPt k) :=
    hu0_eq ▸ DInterval.mem_ofURat rfl
  have hu1I_mem : (DInterval.ofURat ⟨2048 + 21 * (k + 1), 4096⟩).mem (highMeshPt (k + 1)) :=
    hu1_eq ▸ DInterval.mem_ofURat rfl
  have humI_mem : (DInterval.ofURat ⟨4096 + 42 * k + 21, 8192⟩).mem um :=
    hum_eq ▸ DInterval.mem_ofURat rfl
  have hradI_mem : (DInterval.ofURat ⟨21, 8192⟩).mem ((highMeshPt (k + 1) - highMeshPt k) / 2) :=
    hrad_eq ▸ DInterval.mem_ofURat rfl
  have hwt_mem :
      (DInterval.divNat
        (DInterval.sub (DInterval.sq (DInterval.ofURat ⟨4096, 2048 + 21 * k⟩))
          (DInterval.sq (DInterval.ofURat ⟨4096, 2048 + 21 * (k + 1)⟩))) 2).mem
      ((highMeshPt k ^ (-2 : ℤ) - highMeshPt (k + 1) ^ (-2 : ℤ)) / 2) := by
    have hn0_v : (⟨4096, 2048 + 21 * k⟩ : URat).valid = true := by
      unfold URat.valid; exact Nat.ble_eq_true_of_le (by dsimp only; omega)
    have hn1_v : (⟨4096, 2048 + 21 * (k + 1)⟩ : URat).valid = true := by
      unfold URat.valid; exact Nat.ble_eq_true_of_le (by dsimp only; omega)
    have hz0 : highMeshPt k ^ (-2 : ℤ) = (⟨4096, 2048 + 21 * k⟩ : URat).toReal ^ 2 := by
      rw [zpow_neg, zpow_ofNat, ← hu0_eq]; unfold URat.toReal
      have hn0_pos : (0 : ℝ) < ((2048 + 21 * k : Nat) : ℝ) := by positivity
      field_simp [hn0_pos.ne']
    have hz1 : highMeshPt (k + 1) ^ (-2 : ℤ) = (⟨4096, 2048 + 21 * (k + 1)⟩ : URat).toReal ^ 2 := by
      rw [zpow_neg, zpow_ofNat, ← hu1_eq]; unfold URat.toReal
      have hn1_pos : (0 : ℝ) < ((2048 + 21 * (k + 1) : Nat) : ℝ) := by positivity
      field_simp [hn1_pos.ne']
    rw [hz0, hz1]
    simpa using DInterval.mem_divNat
      (DInterval.mem_sub (DInterval.mem_sq (DInterval.mem_ofURat hn0_v))
        (DInterval.mem_sq (DInterval.mem_ofURat hn1_v)))
      (by decide : 1 ≤ 2)
  have honeI_mem : (DInterval.ofNat 1).mem 1 := by simpa using DInterval.mem_ofNat 1
  unfold evalUnivBin at hub
  simp only [nat_add_def, nat_mul_def] at hub
  generalize DInterval.divNat
    (DInterval.sub (DInterval.sq (DInterval.ofURat ⟨4096, 2048 + 21 * k⟩))
      (DInterval.sq (DInterval.ofURat ⟨4096, 2048 + 21 * (k + 1)⟩))) 2 = wtI at hub hwt_mem
  generalize DInterval.ofURat ⟨2048 + 21 * k, 4096⟩ = u0I at hub hu0I_mem
  generalize DInterval.ofURat ⟨2048 + 21 * (k + 1), 4096⟩ = u1I at hub hu1I_mem
  generalize DInterval.ofURat ⟨4096 + 42 * k + 21, 8192⟩ = umI at hub humI_mem
  generalize DInterval.ofURat ⟨21, 8192⟩ = radI at hub hradI_mem
  generalize DInterval.ofNat 1 = oneI at hub honeI_mem
  obtain ⟨⟨sI, cI⟩, hscI, hub⟩ := Option.bind_eq_some_iff.mp hub
  obtain ⟨⟨smI, cmI⟩, hscmI, hub⟩ := Option.bind_eq_some_iff.mp hub
  obtain ⟨gI, hgI, hub⟩ := Option.bind_eq_some_iff.mp hub
  obtain ⟨gmI, hgmI, hub⟩ := Option.bind_eq_some_iff.mp hub
  obtain ⟨gu1I, hgu1I, hub⟩ := Option.bind_eq_some_iff.mp hub
  injection hub with hub_eq
  subst hub_eq
  set uI : DInterval := ⟨u0I.lo, u1I.hi⟩
  have huI_all : ∀ x ∈ Icc (highMeshPt k) (highMeshPt (k + 1)), uI.mem x := fun x hx =>
    ⟨hu0I_mem.1.trans hx.1, hx.2.trans hu1I_mem.2⟩
  have hcm_mem := (DInterval.mem_sinCosChecked hscmI humI_mem).2
  have hgm_mem : gmI.mem (Real.exp (-um ^ 2 / 2)) := by
    have harg : (DInterval.divNat (DInterval.sq umI) 2).mem (um ^ 2 / 2) := by
      simpa using DInterval.mem_divNat (DInterval.mem_sq humI_mem) (by decide : 1 ≤ 2)
    simpa [neg_div] using DInterval.mem_expNegEightChecked hgmI harg
  have hgu1_mem : gu1I.mem (Real.exp (-highMeshPt (k + 1) ^ 2 / 2)) := by
    have harg : (DInterval.divNat (DInterval.sq u1I) 2).mem (highMeshPt (k + 1) ^ 2 / 2) := by
      simpa using DInterval.mem_divNat (DInterval.mem_sq hu1I_mem) (by decide : 1 ≤ 2)
    simpa [neg_div] using DInterval.mem_expNegEightChecked hgu1I harg
  set d0I := DInterval.add (DInterval.neg sI) (DInterval.mul uI gI)
  have hd0I_all : ∀ x ∈ Icc (highMeshPt k) (highMeshPt (k + 1)),
      d0I.mem (-Real.sin x + x * Real.exp (-x ^ 2 / 2)) := by
    intro x hx
    have hxI := huI_all x hx
    have hsx := (DInterval.mem_sinCosChecked hscI hxI).1
    have hgx : gI.mem (Real.exp (-x ^ 2 / 2)) := by
      have harg : (DInterval.divNat (DInterval.sq uI) 2).mem (x ^ 2 / 2) := by
        simpa using DInterval.mem_divNat (DInterval.mem_sq hxI) (by decide : 1 ≤ 2)
      simpa [neg_div] using DInterval.mem_expNegEightChecked hgI harg
    exact DInterval.mem_add (DInterval.mem_neg hsx) (DInterval.mem_mul hxI hgx)
  have hu1_3_mem : (DInterval.mul (DInterval.sq u1I) u1I).mem (highMeshPt (k + 1) ^ 3) := by
    have : highMeshPt (k + 1) ^ 3 = highMeshPt (k + 1) ^ 2 * highMeshPt (k + 1) := by ring
    rw [this]; exact DInterval.mem_mul (DInterval.mem_sq hu1I_mem) hu1I_mem
  have hu1_4_mem : (DInterval.sq (DInterval.sq u1I)).mem (highMeshPt (k + 1) ^ 4) := by
    have : highMeshPt (k + 1) ^ 4 = (highMeshPt (k + 1) ^ 2) ^ 2 := by ring
    rw [this]; exact DInterval.mem_sq (DInterval.mem_sq hu1I_mem)
  have hu1_5_mem : (DInterval.mul (DInterval.sq (DInterval.sq u1I)) u1I).mem
      (highMeshPt (k + 1) ^ 5) := by
    have : highMeshPt (k + 1) ^ 5 = highMeshPt (k + 1) ^ 4 * highMeshPt (k + 1) := by ring
    rw [this]; exact DInterval.mem_mul hu1_4_mem hu1I_mem
  have hu1_6_mem : (DInterval.sq (DInterval.mul (DInterval.sq u1I) u1I)).mem
      (highMeshPt (k + 1) ^ 6) := by
    have : highMeshPt (k + 1) ^ 6 = (highMeshPt (k + 1) ^ 3) ^ 2 := by ring
    rw [this]; exact DInterval.mem_sq hu1_3_mem
  have hu1_pos : 0 < highMeshPt (k + 1) := hu0_pos.trans hu0_lt_u1
  refine
    { cI_mem := fun u hu => (DInterval.mem_sinCosChecked hscI (huI_all u hu)).2
      cmSubGmI_mem := DInterval.mem_sub hcm_mem hgm_mem
      oneSubGu1_nn := by rw [SInt.toReal_maxZero]; exact le_max_left 0 _
      oneSubGu1_le := fun u hu => ?_
      d0I_mem := hd0I_all
      au0_le := fun u hu => ?_
      uISq_mem := fun x hx => DInterval.mem_sq (huI_all x hx)
      uI3_mem := fun u hu => by
        have : u ^ 3 = u ^ 2 * u := by ring
        rw [this]; exact DInterval.mem_mul (DInterval.mem_sq (huI_all u hu)) (huI_all u hu)
      um3_mem := DInterval.mem_pow humI_mem 3
      u0Sq_mem := DInterval.mem_sq hu0I_mem
      u1I_mem := hu1I_mem
      u1Cube_nn := (pow_nonneg hu1_pos.le 3).trans hu1_3_mem.2
      u1Cube_le := fun u hu => (pow_le_pow_left₀ (hu0_pos.trans hu.1).le hu.2 3).trans hu1_3_mem.2
      u1Pow4_mem := hu1_4_mem
      u1Pow5_mem := hu1_5_mem
      u1Pow6_mem := hu1_6_mem
      gHi_nn := by rw [SInt.toReal_maxZero]; exact le_max_left 0 _
      gHi_le := fun u hu => ?_
      wtHi_nn := by rw [SInt.toReal_maxZero]; exact le_max_left 0 _
      wtHi_le := by rw [SInt.toReal_maxZero]; exact hwt_mem.2.trans (le_max_right 0 _) }
  · have hu_pos : 0 < u := hu0_pos.trans hu.1
    have hexp_ge : Real.exp (-highMeshPt (k + 1) ^ 2 / 2) ≤ Real.exp (-u ^ 2 / 2) := by
      refine Real.exp_le_exp.mpr ?_
      have hsq_le := pow_le_pow_left₀ hu_pos.le hu.2 2
      linarith only [hsq_le]
    have hsub_u1 := DInterval.mem_sub honeI_mem
      (⟨le_rfl, le_rfl⟩ : (⟨gu1I.lo, gu1I.lo⟩ : DInterval).mem gu1I.lo.toReal)
    dsimp only
    rw [SInt.toReal_maxZero]
    exact (by linarith only [hexp_ge, hgu1_mem.1, hsub_u1.2] :
      1 - Real.exp (-u ^ 2 / 2) ≤ (DInterval.sub oneI ⟨gu1I.lo, gu1I.lo⟩).hi.toReal).trans
      (le_max_right 0 _)
  · have hu_icc : u ∈ Icc (highMeshPt k) (highMeshPt (k + 1)) := ⟨hu.1.le, hu.2⟩
    have hdist : |u - um| ≤ (highMeshPt (k + 1) - highMeshPt k) / 2 := by
      rw [abs_le]
      exact ⟨by dsimp [um]; linarith only [hu.1, hu.2], by dsimp [um]; linarith only [hu.1, hu.2]⟩
    have hd0_bound : ∀ x ∈ Icc (highMeshPt k) (highMeshPt (k + 1)),
        |-Real.sin x + x * Real.exp (-x ^ 2 / 2)| ≤ (DInterval.absHi d0I).toReal :=
      fun x hx => DInterval.abs_le_absHi (hd0I_all x hx)
    have hd0_nn : 0 ≤ (DInterval.absHi d0I).toReal :=
      (abs_nonneg _).trans (hd0_bound um hum_mem_Icc)
    have hf0_mid : |Real.cos um - Real.exp (-um ^ 2 / 2)| ≤
        (DInterval.absHi (DInterval.sub cmI gmI)).toReal :=
      DInterval.abs_le_absHi (DInterval.mem_sub hcm_mem hgm_mem)
    have hmvt0 := abs_le_mid_add_deriv_mul_rad hu_icc hum_mem_Icc hdist hd0_nn
      (fun x _ => hasDerivAt_cos_sub_gauss x) hd0_bound
    have hmul0 := (DInterval.mem_mul (mem_zero_sint hd0_nn le_rfl) hradI_mem).2
    dsimp only
    rw [SInt.toReal_add]
    linarith only [hmvt0, hf0_mid, hmul0]
  · have hu_icc : u ∈ Icc (highMeshPt k) (highMeshPt (k + 1)) := ⟨hu.1.le, hu.2⟩
    have hgu_mem : gI.mem (Real.exp (-u ^ 2 / 2)) := by
      have harg : (DInterval.divNat (DInterval.sq uI) 2).mem (u ^ 2 / 2) := by
        simpa using DInterval.mem_divNat (DInterval.mem_sq (huI_all u hu_icc)) (by decide : 1 ≤ 2)
      simpa [neg_div] using DInterval.mem_expNegEightChecked hgI harg
    dsimp only
    rw [SInt.toReal_maxZero]
    exact hgu_mem.2.trans (le_max_right 0 _)

private theorem evalBinSharedWithUniv_sound {a0I : DInterval} (ha0 : a0I.mem fourierProfileA0)
    {rl ru R : URat} {sp : StripParamsDI}
    (hsp : computeStripParamsChecked rl ru R = some sp)
    {n k : Nat} {ub : UnivBinDI} (hub : UnivBinValid k ub)
    {sh : BinSharedDI} (hbin : evalBinSharedWithUniv a0I sp n ub = some sh) :
    (∀ u ∈ Ioc (highMeshPt k) (highMeshPt (k + 1)),
      compensatedRealGapA ru.toReal u ≤ sh.auHi.toReal ∧
      actualModulusCap ru.toReal (surrogateStripD R.toReal rl.toReal ru.toReal)
          (surrogateB ru.toReal) u ≤ sh.muHi.toReal ∧
      min (compensatedRadialM4 R.toReal ru.toReal * u ^ 4 / 24)
          (compensatedRadialM5 R.toReal ru.toReal * u ^ 5 / 120) ≤ sh.buBaseHi.toReal ∧
      u ^ 3 ≤ sh.u1CubeHi.toReal ∧
      1 - Real.exp (-u ^ 2 / 2) ≤ sh.oneSubGu1Hi.toReal ∧
      Real.exp (-u ^ 2 / 2) ≤ sh.gHi.toReal ∧
      Real.exp (-u ^ 2 / 2) ^ n ≤ sh.gPowNHi.toReal ∧
      actualModulusCap ru.toReal (surrogateStripD R.toReal rl.toReal ru.toReal)
          (surrogateB ru.toReal) u ^ n ≤ sh.muPowNHi.toReal) ∧
    0 ≤ sh.auHi.toReal ∧ 0 ≤ sh.muHi.toReal ∧ 0 ≤ sh.buBaseHi.toReal ∧
    0 ≤ sh.u1CubeHi.toReal ∧ 0 ≤ sh.oneSubGu1Hi.toReal ∧ 0 ≤ sh.gHi.toReal ∧
    0 ≤ sh.gPowNHi.toReal ∧ 0 ≤ sh.muPowNHi.toReal ∧ 0 ≤ sh.wtHi.toReal ∧
    ((highMeshPt k ^ (-2 : ℤ) - highMeshPt (k + 1) ^ (-2 : ℤ)) / 2) ≤ sh.wtHi.toReal := by
  obtain ⟨_, _, _, hrSub1I, hm4_0, hm4_le, _hm4Hi_0, hm5_0, hm5_le, _hm5Hi_0,
    hD_0, hD_le, hdHi_0, hgMod_0, hgMod_le, _hgModHi_0⟩ := computeStripParamsChecked_sound hsp
  have hu0_pos : 0 < highMeshPt k := by unfold highMeshPt; positivity
  have hu0_lt_u1 : highMeshPt k < highMeshPt (k + 1) := by unfold highMeshPt; push_cast; linarith
  have hu0_le_u1 : highMeshPt k ≤ highMeshPt (k + 1) := hu0_lt_u1.le
  set um := (highMeshPt k + highMeshPt (k + 1)) / 2
  have hum_mem_Icc : um ∈ Icc (highMeshPt k) (highMeshPt (k + 1)) :=
    ⟨by dsimp [um]; linarith only [hu0_le_u1], by dsimp [um]; linarith only [hu0_le_u1]⟩
  have hrad_eq : (⟨21, 8192⟩ : URat).toReal = (highMeshPt (k + 1) - highMeshPt k) / 2 := by
    unfold URat.toReal highMeshPt; push_cast; ring
  have hradI_mem : (DInterval.ofURat ⟨21, 8192⟩).mem ((highMeshPt (k + 1) - highMeshPt k) / 2) :=
    hrad_eq ▸ DInterval.mem_ofURat rfl
  have honeI_mem : (DInterval.ofNat 1).mem 1 := by simpa using DInterval.mem_ofNat 1
  have honeI_hi : (DInterval.ofNat 1).hi.toReal = 1 := by
    rw [DInterval.toReal_ofNat_hi, Nat.cast_one]
  unfold evalBinSharedWithUniv at hbin
  generalize DInterval.ofURat ⟨21, 8192⟩ = radI at hbin hradI_mem
  generalize DInterval.ofNat 1 = oneI at hbin honeI_mem honeI_hi
  simp only [forceHighSInt_eq, forceHighBinShared_eq] at hbin
  obtain ⟨qLo, hqLo, hbin⟩ := Option.bind_eq_some_iff.mp hbin
  obtain ⟨mProfI, hmProfI, hbin⟩ := Option.bind_eq_some_iff.mp hbin
  obtain ⟨mCoordI, hmCoordI, hbin⟩ := Option.bind_eq_some_iff.mp hbin
  injection hbin with hsh
  subst hsh
  set d1I := DInterval.add ub.d0I (DInterval.divNat (DInterval.mul sp.rSub1I ub.uISq) 2)
  set f1Mid := DInterval.add ub.cmSubGmI (DInterval.divNat (DInterval.mul sp.rSub1I ub.um3) 6)
  set muHi := SInt.min oneI.hi (SInt.min mProfI.hi mCoordI.hi)
  have hd1_bound : ∀ x ∈ Icc (highMeshPt k) (highMeshPt (k + 1)),
      |(-Real.sin x + x * Real.exp (-x ^ 2 / 2)) + (ru.toReal - 1) * x ^ 2 / 2| ≤
        (DInterval.absHi d1I).toReal := by
    intro x hx
    have hcubx : (DInterval.divNat (DInterval.mul sp.rSub1I ub.uISq) 2).mem
        ((ru.toReal - 1) * x ^ 2 / 2) := by
      simpa using DInterval.mem_divNat
        (DInterval.mem_mul hrSub1I (hub.uISq_mem x hx)) (by decide : 1 ≤ 2)
    exact DInterval.abs_le_absHi (DInterval.mem_add (hub.d0I_mem x hx) hcubx)
  have hf1_mid : |Real.cos um + (ru.toReal - 1) * um ^ 3 / 6 - Real.exp (-um ^ 2 / 2)| ≤
      (DInterval.absHi f1Mid).toReal := by
    have hcub_mid : (DInterval.divNat (DInterval.mul sp.rSub1I ub.um3) 6).mem
        ((ru.toReal - 1) * um ^ 3 / 6) := by
      simpa using DInterval.mem_divNat (DInterval.mem_mul hrSub1I hub.um3_mem) (by decide : 1 ≤ 6)
    have hrw : Real.cos um + (ru.toReal - 1) * um ^ 3 / 6 - Real.exp (-um ^ 2 / 2) =
        (Real.cos um - Real.exp (-um ^ 2 / 2)) + (ru.toReal - 1) * um ^ 3 / 6 := by ring
    rw [hrw]
    exact DInterval.abs_le_absHi (DInterval.mem_add hub.cmSubGmI_mem hcub_mid)
  have hpt : ∀ u ∈ Ioc (highMeshPt k) (highMeshPt (k + 1)),
      compensatedRealGapA ru.toReal u ≤
        (SInt.max ub.au0Hi
          (SInt.add (DInterval.absHi f1Mid)
            (DInterval.mul ⟨SInt.zero, DInterval.absHi d1I⟩ radI).hi)).toReal ∧
      actualModulusCap ru.toReal (surrogateStripD R.toReal rl.toReal ru.toReal)
          (surrogateB ru.toReal) u ≤ muHi.toReal ∧
      min (compensatedRadialM4 R.toReal ru.toReal * u ^ 4 / 24)
          (compensatedRadialM5 R.toReal ru.toReal * u ^ 5 / 120) ≤
        (SInt.maxZero (SInt.min
          (DInterval.divNat (DInterval.mul ⟨SInt.zero, sp.m4Hi⟩ ub.u1Pow4) 24).hi
          (DInterval.divNat (DInterval.mul ⟨SInt.zero, sp.m5Hi⟩ ub.u1Pow5) 120).hi)).toReal ∧
      u ^ 3 ≤ ub.u1CubeHi.toReal ∧
      1 - Real.exp (-u ^ 2 / 2) ≤ ub.oneSubGu1Hi.toReal ∧
      Real.exp (-u ^ 2 / 2) ≤ ub.gHi.toReal ∧
      Real.exp (-u ^ 2 / 2) ^ n ≤ (DInterval.pow ⟨SInt.zero, ub.gHi⟩ n).hi.toReal ∧
      actualModulusCap ru.toReal (surrogateStripD R.toReal rl.toReal ru.toReal)
          (surrogateB ru.toReal) u ^ n ≤ (DInterval.pow ⟨SInt.zero, muHi⟩ n).hi.toReal := by
    intro u hu
    have hu_icc : u ∈ Icc (highMeshPt k) (highMeshPt (k + 1)) := ⟨hu.1.le, hu.2⟩
    have hu_pos : 0 < u := hu0_pos.trans hu.1
    have hdist : |u - um| ≤ (highMeshPt (k + 1) - highMeshPt k) / 2 := by
      rw [abs_le]
      exact ⟨by dsimp [um]; linarith only [hu.1, hu.2], by dsimp [um]; linarith only [hu.1, hu.2]⟩
    have hd1_nn : 0 ≤ (DInterval.absHi d1I).toReal :=
      (abs_nonneg _).trans (hd1_bound um hum_mem_Icc)
    have hau1 : |Real.cos u + (ru.toReal - 1) * u ^ 3 / 6 - Real.exp (-u ^ 2 / 2)| ≤
        (SInt.add (DInterval.absHi f1Mid)
          (DInterval.mul ⟨SInt.zero, DInterval.absHi d1I⟩ radI).hi).toReal := by
      have hmvt1 := abs_le_mid_add_deriv_mul_rad hu_icc hum_mem_Icc hdist hd1_nn
        (fun x _ => hasDerivAt_cos_add_cubic_sub_gauss (ru.toReal - 1) x) hd1_bound
      have hmul1 := (DInterval.mem_mul (mem_zero_sint hd1_nn le_rfl) hradI_mem).2
      rw [SInt.toReal_add]
      linarith only [hmvt1, hf1_mid, hmul1]
    have hau : compensatedRealGapA ru.toReal u ≤
        (SInt.max ub.au0Hi
          (SInt.add (DInterval.absHi f1Mid)
            (DInterval.mul ⟨SInt.zero, DInterval.absHi d1I⟩ radI).hi)).toReal := by
      unfold compensatedRealGapA
      rw [SInt.toReal_max]
      exact max_le_max (hub.au0_le u hu) hau1
    have hz_nn : 0 ≤ surrogateStripD R.toReal rl.toReal ru.toReal * |u| :=
      mul_nonneg hD_0 (abs_nonneg u)
    have hz_le : surrogateStripD R.toReal rl.toReal ru.toReal * |u| ≤
        (SInt.maxZero (DInterval.mul ⟨SInt.zero, sp.dHi⟩ ub.u1I).hi).toReal := by
      rw [abs_of_pos hu_pos, SInt.toReal_maxZero]
      have hmul_z := mul_le_mul hD_le hu.2 hu_pos.le hdHi_0
      have hmem_z := (DInterval.mem_mul (mem_zero_sint hdHi_0 le_rfl) hub.u1I_mem).2
      exact (hmul_z.trans hmem_z).trans (le_max_right 0 _)
    obtain ⟨hqLo_nn, hqLo_le⟩ := profileQLoChecked_sound ha0 hz_nn hz_le hqLo
    have hm_prof : Real.sqrt
        (1 - 2 * u ^ 2 * fourierProfileQ (surrogateStripD R.toReal rl.toReal ru.toReal * |u|)) ≤
        mProfI.hi.toReal := by
      have hu0_sq_le : highMeshPt k ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ hu0_pos.le hu.1.le 2
      have hprod_ge : 2 * (highMeshPt k ^ 2 * qLo.toReal) ≤
          2 * u ^ 2 * fourierProfileQ (surrogateStripD R.toReal rl.toReal ru.toReal * |u|) := by
        have hm1 := mul_le_mul hu0_sq_le hqLo_le hqLo_nn (sq_nonneg u)
        linarith only [hm1]
      have hsub_mem := DInterval.mem_sub honeI_mem
        (DInterval.mem_mulNat 2 (DInterval.mem_mul hub.u0Sq_mem
          (⟨le_rfl, le_rfl⟩ : (⟨qLo, qLo⟩ : DInterval).mem qLo.toReal)))
      have hrad_le :
          max 0 (1 - 2 * u ^ 2 * fourierProfileQ (surrogateStripD R.toReal rl.toReal ru.toReal * |u|)) ≤
          (SInt.maxZero
            (DInterval.sub oneI (DInterval.mulNat 2 (DInterval.mul ub.u0Sq ⟨qLo, qLo⟩))).hi).toReal := by
        rw [SInt.toReal_maxZero]
        refine max_le_max le_rfl ?_
        have h2cast : ((2 : Nat) : ℝ) * (highMeshPt k ^ 2 * qLo.toReal) =
            2 * (highMeshPt k ^ 2 * qLo.toReal) := by norm_num
        linarith only [hprod_ge, hsub_mem.2, h2cast]
      have hrad0 : 0 ≤ (SInt.maxZero
          (DInterval.sub oneI (DInterval.mulNat 2 (DInterval.mul ub.u0Sq ⟨qLo, qLo⟩))).hi).toReal := by
        rw [SInt.toReal_maxZero]; exact le_max_left 0 _
      have hsq_m := DInterval.mem_sqrtChecked hmProfI (mem_zero_sint hrad0 le_rfl)
      exact (Real.sqrt_le_sqrt ((le_max_right 0 _).trans hrad_le)).trans hsq_m.2
    have hm_coord :
        Real.sqrt (max (Real.cos u ^ 2) ((Real.cos u + (ru.toReal - 1) * u ^ 3 / 6) ^ 2) +
            (u ^ 6 / 36) * compensatedSkewCapG ru.toReal (surrogateB ru.toReal)) ≤
          mCoordI.hi.toReal := by
      have hcu := hub.cI_mem u hu_icc
      have hcAdd_u : (DInterval.add ub.cI (DInterval.divNat (DInterval.mul sp.rSub1I ub.uI3) 6)).mem
          (Real.cos u + (ru.toReal - 1) * u ^ 3 / 6) := by
        refine DInterval.mem_add hcu ?_
        simpa using DInterval.mem_divNat (DInterval.mem_mul hrSub1I (hub.uI3_mem u hu_icc))
          (by decide : 1 ≤ 6)
      have hre_sq : max (Real.cos u ^ 2) ((Real.cos u + (ru.toReal - 1) * u ^ 3 / 6) ^ 2) ≤
          (SInt.max (DInterval.sq ub.cI).hi
            (DInterval.sq (DInterval.add ub.cI
              (DInterval.divNat (DInterval.mul sp.rSub1I ub.uI3) 6))).hi).toReal := by
        rw [SInt.toReal_max]
        exact max_le_max (DInterval.mem_sq hcu).2 (DInterval.mem_sq hcAdd_u).2
      have hu6_le : u ^ 6 ≤ highMeshPt (k + 1) ^ 6 := pow_le_pow_left₀ hu_pos.le hu.2 6
      have him_mem := DInterval.mem_mul
        (by simpa using DInterval.mem_divNat hub.u1Pow6_mem (by decide : 1 ≤ 36))
        (mem_zero_sint hgMod_0 hgMod_le)
      have him_le : (u ^ 6 / 36) * compensatedSkewCapG ru.toReal (surrogateB ru.toReal) ≤
          (DInterval.mul (DInterval.divNat ub.u1Pow6 36) ⟨SInt.zero, sp.gModHi⟩).hi.toReal := by
        have hstep : (u ^ 6 / 36) * compensatedSkewCapG ru.toReal (surrogateB ru.toReal) ≤
            (highMeshPt (k + 1) ^ 6 / 36) * compensatedSkewCapG ru.toReal (surrogateB ru.toReal) :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hu6_le (by positivity)) hgMod_0
        exact hstep.trans him_mem.2
      have hrad_nn_c : 0 ≤ (SInt.add
          (SInt.max (DInterval.sq ub.cI).hi
            (DInterval.sq (DInterval.add ub.cI
              (DInterval.divNat (DInterval.mul sp.rSub1I ub.uI3) 6))).hi)
          (DInterval.mul (DInterval.divNat ub.u1Pow6 36) ⟨SInt.zero, sp.gModHi⟩).hi).toReal := by
        rw [SInt.toReal_add]
        have h1_nn : 0 ≤ max (Real.cos u ^ 2) ((Real.cos u + (ru.toReal - 1) * u ^ 3 / 6) ^ 2) :=
          (sq_nonneg _).trans (le_max_left _ _)
        have h2_nn : 0 ≤ (u ^ 6 / 36) * compensatedSkewCapG ru.toReal (surrogateB ru.toReal) := by
          positivity
        linarith only [h1_nn, hre_sq, h2_nn, him_le]
      have hsq_c := DInterval.mem_sqrtChecked hmCoordI (mem_zero_sint hrad_nn_c le_rfl)
      refine (Real.sqrt_le_sqrt ?_).trans hsq_c.2
      rw [SInt.toReal_add]
      linarith only [hre_sq, him_le]
    have hmu : actualModulusCap ru.toReal (surrogateStripD R.toReal rl.toReal ru.toReal)
        (surrogateB ru.toReal) u ≤ muHi.toReal := by
      unfold actualModulusCap; dsimp only [muHi]
      rw [SInt.toReal_min, SInt.toReal_min, honeI_hi]
      exact min_le_min le_rfl (min_le_min hm_prof hm_coord)
    have hbu_base : min (compensatedRadialM4 R.toReal ru.toReal * u ^ 4 / 24)
        (compensatedRadialM5 R.toReal ru.toReal * u ^ 5 / 120) ≤
        (SInt.maxZero (SInt.min
          (DInterval.divNat (DInterval.mul ⟨SInt.zero, sp.m4Hi⟩ ub.u1Pow4) 24).hi
          (DInterval.divNat (DInterval.mul ⟨SInt.zero, sp.m5Hi⟩ ub.u1Pow5) 120).hi)).toReal := by
      rw [SInt.toReal_maxZero, SInt.toReal_min]
      refine (min_le_min ?_ ?_).trans (le_max_right 0 _)
      · have hstep : compensatedRadialM4 R.toReal ru.toReal * u ^ 4 / 24 ≤
            compensatedRadialM4 R.toReal ru.toReal * highMeshPt (k + 1) ^ 4 / 24 :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu_pos.le hu.2 4) hm4_0) (by positivity)
        have hm := DInterval.mem_divNat
          (DInterval.mem_mul (mem_zero_sint hm4_0 hm4_le) hub.u1Pow4_mem)
          (by decide : 1 ≤ 24)
        exact hstep.trans (by simpa using hm.2)
      · have hstep : compensatedRadialM5 R.toReal ru.toReal * u ^ 5 / 120 ≤
            compensatedRadialM5 R.toReal ru.toReal * highMeshPt (k + 1) ^ 5 / 120 :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu_pos.le hu.2 5) hm5_0) (by positivity)
        have hm := DInterval.mem_divNat
          (DInterval.mem_mul (mem_zero_sint hm5_0 hm5_le) hub.u1Pow5_mem)
          (by decide : 1 ≤ 120)
        exact hstep.trans (by simpa using hm.2)
    have hg_pow : Real.exp (-u ^ 2 / 2) ^ n ≤
        (DInterval.pow ⟨SInt.zero, ub.gHi⟩ n).hi.toReal :=
      (DInterval.mem_pow (mem_zero_sint (Real.exp_pos _).le (hub.gHi_le u hu)) n).2
    have hmu_nn : 0 ≤ actualModulusCap ru.toReal (surrogateStripD R.toReal rl.toReal ru.toReal)
        (surrogateB ru.toReal) u := actualModulusCap_nonneg _ _ _ _
    have hmu_pow : actualModulusCap ru.toReal (surrogateStripD R.toReal rl.toReal ru.toReal)
        (surrogateB ru.toReal) u ^ n ≤ (DInterval.pow ⟨SInt.zero, muHi⟩ n).hi.toReal :=
      (DInterval.mem_pow (mem_zero_sint hmu_nn hmu) n).2
    exact ⟨hau, hmu, hbu_base, hub.u1Cube_le u hu, hub.oneSubGu1_le u hu,
      hub.gHi_le u hu, hg_pow, hmu_pow⟩
  have hu1_in : highMeshPt (k + 1) ∈ Ioc (highMeshPt k) (highMeshPt (k + 1)) :=
    ⟨hu0_lt_u1, le_rfl⟩
  obtain ⟨h1, h2, _h3, _h4, _h5, _h6, h7, h8⟩ := hpt (highMeshPt (k + 1)) hu1_in
  have hau_0 : 0 ≤ compensatedRealGapA ru.toReal (highMeshPt (k + 1)) :=
    (abs_nonneg _).trans (le_max_left _ _)
  have hmu_0 : 0 ≤ actualModulusCap ru.toReal (surrogateStripD R.toReal rl.toReal ru.toReal)
      (surrogateB ru.toReal) (highMeshPt (k + 1)) := actualModulusCap_nonneg _ _ _ _
  refine ⟨hpt, hau_0.trans h1, hmu_0.trans h2, ?_, hub.u1Cube_nn, hub.oneSubGu1_nn,
    hub.gHi_nn, (pow_nonneg (Real.exp_pos _).le n).trans h7,
    (pow_nonneg hmu_0 n).trans h8, hub.wtHi_nn, hub.wtHi_le⟩
  rw [SInt.toReal_maxZero]; exact le_max_left 0 _

private theorem evalBinShared_sound {a0I : DInterval} (ha0 : a0I.mem fourierProfileA0)
    {rl ru R : URat} {sp : StripParamsDI}
    (hsp : computeStripParamsChecked rl ru R = some sp)
    {n k : Nat} {sh : BinSharedDI}
    (hbin : evalBinShared a0I sp n k = some sh) :
    (∀ u ∈ Ioc (highMeshPt k) (highMeshPt (k + 1)),
      compensatedRealGapA ru.toReal u ≤ sh.auHi.toReal ∧
      actualModulusCap ru.toReal (surrogateStripD R.toReal rl.toReal ru.toReal)
          (surrogateB ru.toReal) u ≤ sh.muHi.toReal ∧
      min (compensatedRadialM4 R.toReal ru.toReal * u ^ 4 / 24)
          (compensatedRadialM5 R.toReal ru.toReal * u ^ 5 / 120) ≤ sh.buBaseHi.toReal ∧
      u ^ 3 ≤ sh.u1CubeHi.toReal ∧
      1 - Real.exp (-u ^ 2 / 2) ≤ sh.oneSubGu1Hi.toReal ∧
      Real.exp (-u ^ 2 / 2) ≤ sh.gHi.toReal ∧
      Real.exp (-u ^ 2 / 2) ^ n ≤ sh.gPowNHi.toReal ∧
      actualModulusCap ru.toReal (surrogateStripD R.toReal rl.toReal ru.toReal)
          (surrogateB ru.toReal) u ^ n ≤ sh.muPowNHi.toReal) ∧
    0 ≤ sh.auHi.toReal ∧ 0 ≤ sh.muHi.toReal ∧ 0 ≤ sh.buBaseHi.toReal ∧
    0 ≤ sh.u1CubeHi.toReal ∧ 0 ≤ sh.oneSubGu1Hi.toReal ∧ 0 ≤ sh.gHi.toReal ∧
    0 ≤ sh.gPowNHi.toReal ∧ 0 ≤ sh.muPowNHi.toReal ∧ 0 ≤ sh.wtHi.toReal ∧
    ((highMeshPt k ^ (-2 : ℤ) - highMeshPt (k + 1) ^ (-2 : ℤ)) / 2) ≤ sh.wtHi.toReal := by
  unfold evalBinShared at hbin
  obtain ⟨ub, hub, hbin⟩ := Option.bind_eq_some_iff.mp hbin
  exact evalBinSharedWithUniv_sound ha0 hsp (evalUnivBin_sound hub) hbin

private theorem evalBinForSqrtG_sound {a0I : DInterval} (ha0 : a0I.mem fourierProfileA0)
    {rl ru R : URat} {sp : StripParamsDI}
    (hsp : computeStripParamsChecked rl ru R = some sp)
    {n k : Nat} (_hn : 2 ≤ n) {sh : BinSharedDI}
    (hsh : evalBinShared a0I sp n k = some sh)
    {G_skew : ℝ} {sG contrib : SInt}
    (_hG_nn : 0 ≤ min (compensatedSkewCapG ru.toReal (surrogateB ru.toReal)) G_skew)
    (hsG : Real.sqrt (min (compensatedSkewCapG ru.toReal (surrogateB ru.toReal)) G_skew) ≤ sG.toReal)
    (heval : evalBinForSqrtG n sh sG = some contrib) :
    ∃ C : ℝ,
      (∀ u ∈ Ioc (highMeshPt k) (highMeshPt (k + 1)),
        skewBucketCompensatedEnvelope n R.toReal ru.toReal
          (surrogateStripD R.toReal rl.toReal ru.toReal) (surrogateB ru.toReal) G_skew u ≤ C) ∧
      C * ((highMeshPt k ^ (-2 : ℤ) - highMeshPt (k + 1) ^ (-2 : ℤ)) / 2) ≤ contrib.toReal := by
  obtain ⟨hpt, hauHi_0, hmuHi_0, hbuBase_0, hu1Cube_0, honeSub_0, hgHi_0, hgPowN_0, hmuPowN_0,
    _hwt_0, hwt_le⟩ := evalBinShared_sound ha0 hsp hsh
  set G := min (compensatedSkewCapG ru.toReal (surrogateB ru.toReal)) G_skew
  have hsG_0 : 0 ≤ sG.toReal := (Real.sqrt_nonneg G).trans hsG
  have honeI_mem : (DInterval.ofNat 1).mem 1 := by simpa using DInterval.mem_ofNat 1
  unfold evalBinForSqrtG at heval
  generalize DInterval.ofNat 1 = oneI at heval honeI_mem
  simp only [forceHighSInt_eq] at heval
  obtain ⟨abNormI, habNorm, heval⟩ := Option.bind_eq_some_iff.mp heval
  obtain ⟨onePlusBu2SqrtI, h1bu2, heval⟩ := Option.bind_eq_some_iff.mp heval
  obtain ⟨edgeSqrtI, hedgeSqrt, heval⟩ := Option.bind_eq_some_iff.mp heval
  injection heval with hc_eq
  subst hc_eq
  set buHi := (DInterval.divNat (DInterval.mul ⟨SInt.zero, sG⟩ ⟨SInt.zero, sh.u1CubeHi⟩) 6).hi
  set capBHi := SInt.add sh.buBaseHi
    (DInterval.mul ⟨SInt.zero, buHi⟩ ⟨SInt.zero, sh.oneSubGu1Hi⟩).hi
  set buSqHi := (DInterval.sq ⟨SInt.zero, buHi⟩).hi
  set wHi := (DInterval.mul ⟨SInt.zero, sh.gHi⟩ ⟨SInt.zero, onePlusBu2SqrtI.hi⟩).hi
  set geomHi := geomSumUpperAux ⟨SInt.zero, sh.muHi⟩ ⟨SInt.zero, wHi⟩ n n
  set rpowHi := (DInterval.pow ⟨SInt.zero, onePlusBu2SqrtI.hi⟩ (Nat.sub n 2)).hi
  set ch2 := Nat.div (Nat.mul n (Nat.sub n 1)) 2
  set part2Hi := (DInterval.mul (DInterval.mulNat ch2 ⟨SInt.zero, buSqHi⟩)
    (DInterval.mul ⟨SInt.zero, sh.gPowNHi⟩ ⟨SInt.zero, rpowHi⟩)).hi
  set t1Hi := SInt.add (DInterval.mul ⟨SInt.zero, abNormI.hi⟩ ⟨SInt.zero, geomHi⟩).hi part2Hi
  set t2Hi := SInt.add sh.muPowNHi
    (DInterval.mul ⟨SInt.zero, sh.gPowNHi⟩ ⟨SInt.zero, edgeSqrtI.hi⟩).hi
  set capK := SInt.min t1Hi t2Hi
  refine ⟨capK.toReal, ?_, ?_⟩
  · intro u hu
    obtain ⟨hau, hmu, hbu_base, hu3, hone_sub_g, hg_u, hg_pow_n, hmu_pow_n⟩ := hpt u hu
    have hu_pos : 0 < u := (by unfold highMeshPt; positivity : 0 < highMeshPt k).trans hu.1
    unfold skewBucketCompensatedEnvelope compensatedTelescopeBound
    dsimp only
    change min _ _ ≤ capK.toReal
    set g_u := Real.exp (-u ^ 2 / 2)
    set b_u := Real.sqrt G * u ^ 3 / 6
    set W_u := g_u * Real.sqrt (1 + b_u ^ 2)
    set m_u := actualModulusCap ru.toReal (surrogateStripD R.toReal rl.toReal ru.toReal)
      (surrogateB ru.toReal) u
    set A_u := compensatedRealGapA ru.toReal u
    set B_u := compensatedImagGapB (compensatedRadialM4 R.toReal ru.toReal)
      (compensatedRadialM5 R.toReal ru.toReal) G u
    have hbu_nn : 0 ≤ b_u := by dsimp [b_u]; positivity
    have hbu_le : b_u ≤ buHi.toReal := by
      have hmul_bu := DInterval.mem_divNat
        (DInterval.mem_mul (mem_zero_sint (Real.sqrt_nonneg G) hsG)
          (mem_zero_sint (pow_nonneg hu_pos.le 3) hu3))
        (by decide : 1 ≤ 6)
      exact by simpa [b_u, div_eq_mul_inv, mul_assoc] using hmul_bu.2
    have hBu_nn : 0 ≤ B_u := by
      unfold B_u compensatedImagGapB
      have h1g : 0 ≤ 1 - g_u := by
        have : g_u ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg u])
        linarith only [this]
      have hm45 : 0 ≤ min (compensatedRadialM4 R.toReal ru.toReal * u ^ 4 / 24)
          (compensatedRadialM5 R.toReal ru.toReal * u ^ 5 / 120) := by
        have hsp_s := computeStripParamsChecked_sound hsp
        exact le_min (by have := hsp_s.2.2.2.2.1; positivity)
          (by have := hsp_s.2.2.2.2.2.2.2.1; positivity)
      exact add_nonneg hm45 (mul_nonneg hbu_nn h1g)
    have hBu_le : B_u ≤ capBHi.toReal := by
      unfold B_u compensatedImagGapB
      have h1g_nn : 0 ≤ 1 - g_u := by
        have : g_u ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg u])
        linarith only [this]
      have hprod_mem := DInterval.mem_mul (mem_zero_sint hbu_nn hbu_le)
        (mem_zero_sint h1g_nn hone_sub_g)
      dsimp only [capBHi]
      rw [SInt.toReal_add]
      exact add_le_add hbu_base hprod_mem.2
    have hAu_nn : 0 ≤ A_u := (abs_nonneg _).trans (le_max_left _ _)
    have ha2 := (DInterval.mem_sq (mem_zero_sint hAu_nn hau)).2
    have hb2 := (DInterval.mem_sq (mem_zero_sint hBu_nn hBu_le)).2
    have habSq_mem : (⟨SInt.zero, SInt.add (DInterval.sq ⟨SInt.zero, sh.auHi⟩).hi
        (DInterval.sq ⟨SInt.zero, capBHi⟩).hi⟩ : DInterval).mem
        ((DInterval.sq ⟨SInt.zero, sh.auHi⟩).hi.toReal + (DInterval.sq ⟨SInt.zero, capBHi⟩).hi.toReal) := by
      refine mem_zero_sint ?_ (by rw [SInt.toReal_add])
      have : 0 ≤ A_u ^ 2 + B_u ^ 2 := by positivity
      linarith only [this, ha2, hb2]
    have habNorm_le : Real.sqrt (A_u ^ 2 + B_u ^ 2) ≤ abNormI.hi.toReal :=
      (Real.sqrt_le_sqrt (by linarith only [ha2, hb2])).trans
        (DInterval.mem_sqrtChecked habNorm habSq_mem).2
    have hbuSq_le : b_u ^ 2 ≤ buSqHi.toReal :=
      (DInterval.mem_sq (mem_zero_sint hbu_nn hbu_le)).2
    have h1bu2_mem := DInterval.mem_sqrtChecked h1bu2
      (DInterval.mem_add honeI_mem
        (mem_zero_sint (sq_nonneg b_u) hbuSq_le))
    have hW_nn : 0 ≤ W_u := by dsimp [W_u]; positivity
    have hW_le : W_u ≤ wHi.toReal :=
      (DInterval.mem_mul (mem_zero_sint (Real.exp_pos _).le hg_u)
        (mem_zero_sint (Real.sqrt_nonneg _) h1bu2_mem.2)).2
    have hmu_0 : 0 ≤ m_u := actualModulusCap_nonneg _ _ _ _
    have hgeom_le : (∑ j ∈ Finset.range n, m_u ^ j * W_u ^ (n - 1 - j)) ≤ geomHi.toReal :=
      geomSumUpperAux_sound (mem_zero_sint hmu_0 hmu) (mem_zero_sint hW_nn hW_le) n n
    have hgeom_nn : 0 ≤ ∑ j ∈ Finset.range n, m_u ^ j * W_u ^ (n - 1 - j) :=
      Finset.sum_nonneg fun _ _ => mul_nonneg (pow_nonneg hmu_0 _) (pow_nonneg hW_nn _)
    have hrpow_eq : (1 + b_u ^ 2) ^ (((n - 2 : ℕ) : ℝ) / 2) =
        Real.sqrt (1 + b_u ^ 2) ^ (n - 2) := by
      symm
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      congr 1; ring
    have hrpow_le : (1 + b_u ^ 2) ^ (((n - 2 : ℕ) : ℝ) / 2) ≤ rpowHi.toReal := by
      rw [hrpow_eq]
      have hp := (DInterval.mem_pow (mem_zero_sint (Real.sqrt_nonneg _) h1bu2_mem.2) (n - 2)).2
      simpa only [rpowHi, nat_sub_def] using hp
    have hch2_eq : (Nat.choose n 2 : ℝ) = (ch2 : ℝ) := by
      dsimp only [ch2]
      simp only [nat_div_def, nat_mul_def, nat_sub_def]
      rw [Nat.choose_two_right]
    have ht1_le :
        Real.sqrt (A_u ^ 2 + B_u ^ 2) * (∑ j ∈ Finset.range n, m_u ^ j * W_u ^ (n - 1 - j)) +
          (Nat.choose n 2 : ℝ) * b_u ^ 2 * g_u ^ n * (1 + b_u ^ 2) ^ (((n - 2 : ℕ) : ℝ) / 2) ≤
        t1Hi.toReal := by
      have hp1 := (DInterval.mem_mul
        (mem_zero_sint (Real.sqrt_nonneg _) habNorm_le)
        (mem_zero_sint hgeom_nn hgeom_le)).2
      have hcb_mem : (DInterval.mulNat ch2 ⟨SInt.zero, buSqHi⟩).mem ((Nat.choose n 2 : ℝ) * b_u ^ 2) := by
        rw [hch2_eq]
        exact DInterval.mem_mulNat ch2 (mem_zero_sint (sq_nonneg b_u) hbuSq_le)
      have hgr_mem := DInterval.mem_mul
        (mem_zero_sint (pow_nonneg (Real.exp_pos _).le n) hg_pow_n)
        (mem_zero_sint (Real.rpow_nonneg (by positivity) _) hrpow_le)
      have hp2 : (Nat.choose n 2 : ℝ) * b_u ^ 2 * g_u ^ n * (1 + b_u ^ 2) ^ (((n - 2 : ℕ) : ℝ) / 2) ≤
          part2Hi.toReal := by
        have hm := (DInterval.mem_mul hcb_mem hgr_mem).2
        simpa only [mul_assoc] using hm
      dsimp only [t1Hi]
      rw [SInt.toReal_add]
      exact add_le_add hp1 hp2
    have hedge_mem := DInterval.mem_sqrtChecked hedgeSqrt
      (DInterval.mem_add honeI_mem
        (by
          have hm := DInterval.mem_mulNat (n * n) (mem_zero_sint (sq_nonneg b_u) hbuSq_le)
          have hcast : ((n * n : Nat) : ℝ) * b_u ^ 2 = (n : ℝ) ^ 2 * b_u ^ 2 := by push_cast; ring
          simpa only [nat_mul_def, hcast] using hm))
    have ht2_le : m_u ^ n + g_u ^ n * Real.sqrt (1 + (n : ℝ) ^ 2 * b_u ^ 2) ≤ t2Hi.toReal := by
      have hm := (DInterval.mem_mul
        (mem_zero_sint (pow_nonneg (Real.exp_pos _).le n) hg_pow_n)
        (mem_zero_sint (Real.sqrt_nonneg _) hedge_mem.2)).2
      dsimp only [t2Hi]
      rw [SInt.toReal_add]
      exact add_le_add hmu_pow_n hm
    dsimp only [capK]
    rw [SInt.toReal_min]
    exact min_le_min ht1_le ht2_le
  · -- `capK.toReal * weight ≤ contrib.toReal`:
    -- Observe `0 ≤ capK.toReal` immediately because `0 ≤ skewBucketCompensatedEnvelope ... (highMeshPt (k + 1))`
    -- (no need to re-walk `t1Hi`/`t2Hi`!):
    have hbuHi_0 : 0 ≤ buHi.toReal :=
      (by positivity : 0 ≤ sG.toReal * sh.u1CubeHi.toReal / (6 : Nat)).trans
        (DInterval.mem_divNat
          (DInterval.mem_mul (mem_zero_sint hsG_0 le_rfl) (mem_zero_sint hu1Cube_0 le_rfl))
          (by decide : 1 ≤ 6)).2
    have hcapBHi_0 : 0 ≤ capBHi.toReal := by
      dsimp only [capBHi]; rw [SInt.toReal_add]
      have hm := (DInterval.mem_mul (mem_zero_sint hbuHi_0 le_rfl) (mem_zero_sint honeSub_0 le_rfl)).2
      have hprod_0 : 0 ≤ buHi.toReal * sh.oneSubGu1Hi.toReal := by positivity
      linarith only [hbuBase_0, hm, hprod_0]
    have habSq_0 : 0 ≤ (DInterval.sq ⟨SInt.zero, sh.auHi⟩).hi.toReal +
        (DInterval.sq ⟨SInt.zero, capBHi⟩).hi.toReal :=
      add_nonneg ((sq_nonneg _).trans (DInterval.mem_sq (mem_zero_sint hauHi_0 le_rfl)).2)
        ((sq_nonneg _).trans (DInterval.mem_sq (mem_zero_sint hcapBHi_0 le_rfl)).2)
    have habN_0 : 0 ≤ abNormI.hi.toReal :=
      (Real.sqrt_nonneg _).trans (DInterval.mem_sqrtChecked habNorm
        (mem_zero_sint habSq_0 (by rw [SInt.toReal_add]))).2
    have hbuSqHi_0 : 0 ≤ buSqHi.toReal :=
      (sq_nonneg _).trans (DInterval.mem_sq (mem_zero_sint hbuHi_0 le_rfl)).2
    have h1bu2_0 : 0 ≤ onePlusBu2SqrtI.hi.toReal :=
      (Real.sqrt_nonneg _).trans (DInterval.mem_sqrtChecked h1bu2
        (DInterval.mem_add honeI_mem
          (mem_zero_sint hbuSqHi_0 le_rfl))).2
    have hwHi_0 : 0 ≤ wHi.toReal :=
      (by positivity : 0 ≤ sh.gHi.toReal * onePlusBu2SqrtI.hi.toReal).trans
        (DInterval.mem_mul (mem_zero_sint hgHi_0 le_rfl) (mem_zero_sint h1bu2_0 le_rfl)).2
    have hgeom_0 : 0 ≤ geomHi.toReal :=
      (Finset.sum_nonneg fun _ _ => mul_nonneg (pow_nonneg hmuHi_0 _) (pow_nonneg hwHi_0 _)).trans
        (geomSumUpperAux_sound (mem_zero_sint hmuHi_0 le_rfl) (mem_zero_sint hwHi_0 le_rfl) n n)
    have hp1_0 : 0 ≤ (DInterval.mul ⟨SInt.zero, abNormI.hi⟩ ⟨SInt.zero, geomHi⟩).hi.toReal :=
      (by positivity : 0 ≤ abNormI.hi.toReal * geomHi.toReal).trans
        (DInterval.mem_mul (mem_zero_sint habN_0 le_rfl) (mem_zero_sint hgeom_0 le_rfl)).2
    have hrpow_0 : 0 ≤ rpowHi.toReal :=
      (pow_nonneg h1bu2_0 _).trans
        (DInterval.mem_pow (mem_zero_sint h1bu2_0 le_rfl) _).2
    have hp2_0 : 0 ≤ part2Hi.toReal := by
      have hcb := DInterval.mem_mulNat ch2 (mem_zero_sint hbuSqHi_0 le_rfl)
      have hgr := DInterval.mem_mul (mem_zero_sint hgPowN_0 le_rfl) (mem_zero_sint hrpow_0 le_rfl)
      exact (by positivity : 0 ≤ ((ch2 : ℝ) * buSqHi.toReal) * (sh.gPowNHi.toReal * rpowHi.toReal)).trans
        (DInterval.mem_mul hcb hgr).2
    have hedge_0 : 0 ≤ edgeSqrtI.hi.toReal :=
      (Real.sqrt_nonneg _).trans (DInterval.mem_sqrtChecked hedgeSqrt
        (DInterval.mem_add honeI_mem
          (DInterval.mem_mulNat (Nat.mul n n) (mem_zero_sint hbuSqHi_0 le_rfl)))).2
    have hp_edge_0 : 0 ≤ (DInterval.mul ⟨SInt.zero, sh.gPowNHi⟩ ⟨SInt.zero, edgeSqrtI.hi⟩).hi.toReal :=
      (by positivity : 0 ≤ sh.gPowNHi.toReal * edgeSqrtI.hi.toReal).trans
        (DInterval.mem_mul (mem_zero_sint hgPowN_0 le_rfl) (mem_zero_sint hedge_0 le_rfl)).2
    have hcapK_nn : 0 ≤ capK.toReal := by
      dsimp only [capK, t1Hi, t2Hi]
      rw [SInt.toReal_min, SInt.toReal_add, SInt.toReal_add]
      exact le_min (by linarith only [hp1_0, hp2_0]) (by linarith only [hmuPowN_0, hp_edge_0])
    have hwt_real_0 : 0 ≤ (highMeshPt k ^ (-2 : ℤ) - highMeshPt (k + 1) ^ (-2 : ℤ)) / 2 := by
      have hk_pos : 0 < highMeshPt k := by unfold highMeshPt; positivity
      have hlt_k : highMeshPt k ≤ highMeshPt (k + 1) := by unfold highMeshPt; push_cast; linarith
      have hle : highMeshPt k ^ 2 ≤ highMeshPt (k + 1) ^ 2 :=
        pow_le_pow_left₀ hk_pos.le hlt_k 2
      rw [zpow_neg, zpow_ofNat, zpow_neg, zpow_ofNat]
      have hinv := inv_anti₀ (pow_pos hk_pos 2) hle
      linarith only [hinv]
    exact (DInterval.mem_mul (mem_zero_sint hcapK_nn le_rfl) (mem_zero_sint hwt_real_0 hwt_le)).2

private theorem evalTailForSqrtG_sound {n : Nat} (hn : 2 ≤ n)
    {G : ℝ} {sG tailHi : SInt}
    (_hG_nn : 0 ≤ G) (hsG : Real.sqrt G ≤ sG.toReal)
    (h : evalTailForSqrtG n sG = some tailHi) :
    compensatedTailBound n (25 / 8 : ℝ) G ≤ tailHi.toReal := by
  set T : ℝ := 25 / 8
  have hTI : (DInterval.ofURat ⟨25, 8⟩).mem T := by
    simpa [URat.toReal, T] using DInterval.mem_ofURat (q := ⟨25, 8⟩) (by decide)
  have hinvTI : (DInterval.ofURat ⟨8, 25⟩).mem (1 / T) := by
    simpa [URat.toReal, T] using DInterval.mem_ofURat (q := ⟨8, 25⟩) (by decide)
  unfold evalTailForSqrtG at h
  generalize DInterval.ofURat ⟨25, 8⟩ = tI at h hTI
  generalize DInterval.ofURat ⟨8, 25⟩ = invTI at h hinvTI
  dsimp only at h
  obtain ⟨hden_pos, h⟩ := guard_cond_eq_some h
  obtain ⟨eT, heT, h⟩ := Option.bind_eq_some_iff.mp h
  injection h with ht
  subst ht
  have heT_mem : eT.mem (Real.exp (-T ^ 2 / 2)) := by
    have harg : (DInterval.divNat (DInterval.sq tI) 2).mem (T ^ 2 / 2) := by
      simpa using DInterval.mem_divNat (DInterval.mem_sq hTI) (by decide : 1 ≤ 2)
    simpa [neg_div] using DInterval.mem_expNegEightChecked heT harg
  have hexp_n : Real.exp (-(n : ℝ) * T ^ 2 / 2) = Real.exp (-T ^ 2 / 2) ^ n := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have heNT : Real.exp (-(n : ℝ) * T ^ 2 / 2) ≤ (DInterval.pow eT n).hi.toReal :=
    hexp_n ▸ (DInterval.mem_pow heT_mem n).2
  have hdenom_mem : (DInterval.mulNat n tI).mem ((n : ℝ) * T) :=
    DInterval.mem_mulNat n hTI
  have hfac1 : Real.exp (-(n : ℝ) * T ^ 2 / 2) / ((n : ℝ) * T) ≤
      (DInterval.divPos ⟨SInt.zero, (DInterval.pow eT n).hi⟩
        (DInterval.mulNat n tI)).hi.toReal :=
    (DInterval.mem_divPos hden_pos (mem_zero_sint (Real.exp_pos _).le heNT) hdenom_mem).2
  have hT3 : T ^ (-3 : ℤ) = (1 / T) ^ 3 := by
    rw [zpow_neg, zpow_ofNat, one_div_pow, one_div]
  have hfac2 : T ^ (-3 : ℤ) + (n : ℝ) * Real.sqrt G / 6 ≤
      (SInt.add (DInterval.pow invTI 3).hi
        (DInterval.divNat (DInterval.mulNat n ⟨SInt.zero, sG⟩) 6).hi).toReal := by
    rw [SInt.toReal_add, hT3]
    have hp1 := (DInterval.mem_pow hinvTI 3).2
    have hp2 := DInterval.mem_divNat
      (DInterval.mem_mulNat n (mem_zero_sint (Real.sqrt_nonneg G) hsG))
      (by decide : 1 ≤ 6)
    exact add_le_add hp1 (by simpa using hp2.2)
  have hp1_tail : 1 / (2 * T ^ 2) ≤
      (DInterval.divNat (DInterval.sq invTI) 2).hi.toReal := by
    have hrw : 1 / (2 * T ^ 2) = (1 / T) ^ 2 / 2 := by dsimp [T]; norm_num
    rw [hrw]
    simpa using (DInterval.mem_divNat (DInterval.mem_sq hinvTI) (by decide : 1 ≤ 2)).2
  unfold compensatedTailBound
  rw [SInt.toReal_add]
  refine add_le_add hp1_tail ?_
  have hf1_0 : 0 ≤ Real.exp (-(n : ℝ) * T ^ 2 / 2) / ((n : ℝ) * T) := by
    have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    dsimp [T]; positivity
  have hf2_0 : 0 ≤ T ^ (-3 : ℤ) + (n : ℝ) * Real.sqrt G / 6 := by
    rw [hT3]; dsimp [T]; positivity
  exact (DInterval.mem_mul (mem_zero_sint hf1_0 hfac1) (mem_zero_sint hf2_0 hfac2)).2

/-! ### 2.4 Binary-Tree Accumulation & Master `checkHighStripRow4_sound` -/

private theorem evalHighBinsTree_sound
    {f : Nat → Option (SInt × SInt × SInt × SInt)}
    {proj : SInt × SInt × SInt × SInt → SInt}
    (hproj_zero : proj (SInt.zero, SInt.zero, SInt.zero, SInt.zero) = SInt.zero)
    (hproj_add : ∀ a b, proj (addQuadSInt a b) = SInt.add (proj a) (proj b))
    {E : ℝ → ℝ}
    (hbin : ∀ k, ∀ q, f k = some q →
      ∃ C : ℝ,
        (∀ u ∈ Ioc (highMeshPt k) (highMeshPt (k + 1)), E u ≤ C) ∧
        C * ((highMeshPt k ^ (-2 : ℤ) - highMeshPt (k + 1) ^ (-2 : ℤ)) / 2) ≤ (proj q).toReal) :
    ∀ fuel lo len out,
      evalHighBinsTree f fuel lo len = some out →
      ∃ caps : ℕ → ℝ,
        (∀ k ∈ Finset.Ico lo (lo + len),
          ∀ u ∈ Ioc (highMeshPt k) (highMeshPt (k + 1)), E u ≤ caps k) ∧
        (∑ k ∈ Finset.Ico lo (lo + len),
          caps k * ((highMeshPt k ^ (-2 : ℤ) - highMeshPt (k + 1) ^ (-2 : ℤ)) / 2)) ≤
          (proj out).toReal := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ h; cases h
  | succ fuel' ih =>
    intro lo len out h
    cases len with
    | zero =>
      unfold evalHighBinsTree at h
      injection h with hout
      subst hout
      refine ⟨fun _ => 0, fun k hk => by simp at hk, ?_⟩
      simp [hproj_zero, SInt.toReal_zero]
    | succ len1 =>
      cases len1 with
      | zero =>
        unfold evalHighBinsTree at h
        obtain ⟨C, hC_pt, hC_wt⟩ := hbin lo out h
        refine ⟨fun _ => C, fun k hk => ?_, ?_⟩
        · have hk_eq : k = lo := by rw [Finset.mem_Ico] at hk; omega
          subst hk_eq; exact hC_pt
        · have hico : Finset.Ico lo (lo + 1) = {lo} := by
            ext x; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
          rw [hico, Finset.sum_singleton]
          exact hC_wt
      | succ len2 =>
        set len := len2 + 2
        change evalHighBinsTree f (fuel' + 1) lo len = some out at h
        have hstep : evalHighBinsTree f (fuel' + 1) lo len =
            Option.bind (evalHighBinsTree f fuel' lo (Nat.div len 2)) fun left =>
            Option.bind (evalHighBinsTree f fuel' (Nat.add lo (Nat.div len 2)) (Nat.sub len (Nat.div len 2))) fun right =>
              some (addQuadSInt left right) := rfl
        rw [hstep] at h
        obtain ⟨left, hL, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨right, hR, h⟩ := Option.bind_eq_some_iff.mp h
        injection h with hout
        subst hout
        obtain ⟨capsL, hcapsL, hsumL⟩ := ih lo (Nat.div len 2) left hL
        obtain ⟨capsR, hcapsR, hsumR⟩ :=
          ih (Nat.add lo (Nat.div len 2)) (Nat.sub len (Nat.div len 2)) right hR
        simp only [nat_div_def, nat_add_def, nat_sub_def] at hcapsL hsumL hcapsR hsumR
        set mid := lo + len / 2
        have hsplit : mid + (len - len / 2) = lo + len := by omega
        rw [hsplit] at hcapsR hsumR
        let caps : ℕ → ℝ := fun k => if k < mid then capsL k else capsR k
        refine ⟨caps, fun k hk => ?_, ?_⟩
        · rw [Finset.mem_Ico] at hk
          by_cases hlt : k < mid
          · simp only [caps, hlt, ↓reduceIte]
            exact hcapsL k (Finset.mem_Ico.mpr ⟨hk.1, hlt⟩)
          · simp only [caps, hlt, ↓reduceIte]
            exact hcapsR k (Finset.mem_Ico.mpr ⟨by omega, hk.2⟩)
        · rw [hproj_add, SInt.toReal_add,
            ← Finset.sum_Ico_consecutive _ (by omega : lo ≤ mid) (by omega : mid ≤ lo + len)]
          have hL_eq :
              (∑ k ∈ Finset.Ico lo mid,
                caps k * ((highMeshPt k ^ (-2 : ℤ) - highMeshPt (k + 1) ^ (-2 : ℤ)) / 2)) =
              (∑ k ∈ Finset.Ico lo mid,
                capsL k * ((highMeshPt k ^ (-2 : ℤ) - highMeshPt (k + 1) ^ (-2 : ℤ)) / 2)) :=
            Finset.sum_congr rfl fun k hk => by
              have hlt : k < mid := (Finset.mem_Ico.mp hk).2
              simp [caps, hlt]
          have hR_eq :
              (∑ k ∈ Finset.Ico mid (lo + len),
                caps k * ((highMeshPt k ^ (-2 : ℤ) - highMeshPt (k + 1) ^ (-2 : ℤ)) / 2)) =
              (∑ k ∈ Finset.Ico mid (lo + len),
                capsR k * ((highMeshPt k ^ (-2 : ℤ) - highMeshPt (k + 1) ^ (-2 : ℤ)) / 2)) :=
            Finset.sum_congr rfl fun k hk => by
              have hge : ¬ k < mid := not_lt.mpr (Finset.mem_Ico.mp hk).1
              simp [caps, hge]
          rw [hL_eq, hR_eq]
          exact add_le_add hsumL hsumR

private theorem computeBucketSqrtG_sound {gModHi : SInt} {gCap : URat} {sG : SInt}
    (hgCap : gCap.valid = true) {gModReal : ℝ}
    (hgMod0 : 0 ≤ gModReal) (hgMod_le : gModReal ≤ gModHi.toReal)
    (h : computeBucketSqrtG gModHi gCap = some sG) :
    0 ≤ min gModReal gCap.toReal ∧
      Real.sqrt (min gModReal gCap.toReal) ≤ sG.toReal := by
  unfold computeBucketSqrtG at h
  simp only [forceHighSInt_eq] at h
  obtain ⟨sqI, hsq, hsG⟩ := Option.bind_eq_some_iff.mp h
  injection hsG with hsG'
  subst hsG'
  have hnn : 0 ≤ min gModReal gCap.toReal := le_min hgMod0 gCap.toReal_nonneg
  have hle : min gModReal gCap.toReal ≤ (SInt.min gModHi (DInterval.ofURat gCap).hi).toReal := by
    rw [SInt.toReal_min]
    exact min_le_min hgMod_le (DInterval.mem_ofURat hgCap).2
  exact ⟨hnn, (DInterval.mem_sqrtChecked hsq (mem_zero_sint hnn hle)).2⟩

private theorem single_bucket_high_sound
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {rl ru R gCap cap : URat} {n : Nat} (hn : 2 ≤ n)
    (hsupp : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ R.toReal)
    (hρ : thirdAbsoluteMoment P ∈ Icc rl.toReal ru.toReal)
    (hγ_sq : thirdSignedMoment P ^ 2 ≤ gCap.toReal)
    (hcap_v : cap.valid = true)
    {a0I : DInterval} (_ha0 : a0I.mem fourierProfileA0)
    {sp : StripParamsDI} (hsp : computeStripParamsChecked rl ru R = some sp)
    {sG midHi tailHi : SInt}
    (hG_nn : 0 ≤ min (compensatedSkewCapG ru.toReal (surrogateB ru.toReal)) gCap.toReal)
    (hsG : Real.sqrt (min (compensatedSkewCapG ru.toReal (surrogateB ru.toReal)) gCap.toReal) ≤ sG.toReal)
    {caps : ℕ → ℝ}
    (hcaps : ∀ k ∈ Finset.Ico 0 (0 + 512),
      ∀ u ∈ Ioc (highMeshPt k) (highMeshPt (k + 1)),
        skewBucketCompensatedEnvelope n R.toReal ru.toReal
          (surrogateStripD R.toReal rl.toReal ru.toReal) (surrogateB ru.toReal) gCap.toReal u ≤ caps k)
    (hmid : (∑ k ∈ Finset.Ico 0 (0 + 512),
        caps k * ((highMeshPt k ^ (-2 : ℤ) - highMeshPt (k + 1) ^ (-2 : ℤ)) / 2)) ≤ midHi.toReal)
    (htail : evalTailForSqrtG n sG = some tailHi)
    (hble : SInt.ble (SInt.add midHi tailHi) (DInterval.ofURat cap).lo = true) :
    fourierHighIntegral P n ≤ cap.toReal := by
  have hsp_s := computeStripParamsChecked_sound hsp
  have hT_le_pi : (25 / 8 : ℝ) ≤ Real.pi := by
    linarith [Real.pi_gt_d2]
  have hmesh := hP.fourierHighIntegral_le_skew_bucket_mesh hsupp hn (K := 512) (T := 25 / 8)
    (pts := highMeshPt) (caps := caps)
    (by unfold highMeshPt; norm_num)
    (by unfold highMeshPt; norm_num)
    (fun k _ => by unfold highMeshPt; push_cast; linarith)
    hT_le_pi (by linarith only [hsp_s.1]) hρ gCap.toReal_nonneg hγ_sq
    (fun k hk => hcaps k (Finset.mem_Ico.mpr ⟨Nat.zero_le k, by omega⟩))
  rw [Nat.zero_add, ← Finset.range_eq_Ico] at hmid
  have htail_s := evalTailForSqrtG_sound hn hG_nn hsG htail
  have htot_le : midHi.toReal + tailHi.toReal ≤ cap.toReal := by
    have hb := (SInt.ble_iff_toReal_le _ _).mp hble
    rw [SInt.toReal_add] at hb
    exact hb.trans (DInterval.mem_ofURat hcap_v).1
  linarith only [hmesh, hmid, htail_s, htot_le]

private theorem evalHighBinsSlice_implies_tree
    (a0I : DInterval) (sp : StripParamsDI) (n : Nat) (sG0 sG1 sG2 sG3 : SInt) :
    ∀ fuel lo (xs rest : List UnivBinDI) (out : (SInt × SInt × SInt × SInt) × List UnivBinDI),
      (∀ i, (hi : i < xs.length) → evalUnivBin (lo + i) = some (xs[i]'hi)) →
      evalHighBinsSlice (evalBinQuadWithUniv a0I sp n sG0 sG1 sG2 sG3)
        fuel xs.length (xs ++ rest) = some out →
      out.2 = rest ∧
        evalHighBinsTree (evalBinQuad a0I sp n sG0 sG1 sG2 sG3) fuel lo xs.length = some out.1 := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ h; cases h
  | succ fuel' ih =>
    intro lo xs rest out hxs h
    cases xs with
    | nil =>
      simp only [List.length_nil, List.nil_append] at h ⊢
      unfold evalHighBinsSlice at h
      injection h with hout
      subst hout
      exact ⟨rfl, rfl⟩
    | cons x0 xs1 =>
      cases xs1 with
      | nil =>
        simp only [List.length_cons, List.length_nil, Nat.zero_add, List.cons_append,
          List.nil_append] at h ⊢
        unfold evalHighBinsSlice at h
        dsimp only at h
        obtain ⟨q, hq, hout⟩ := Option.bind_eq_some_iff.mp h
        injection hout with hout'
        subst hout'
        have hub0 : evalUnivBin lo = some x0 := by
          simpa using hxs 0 (by simp)
        refine ⟨rfl, ?_⟩
        have htree1 :
            evalHighBinsTree (evalBinQuad a0I sp n sG0 sG1 sG2 sG3) (fuel' + 1) lo 1 =
              evalBinQuad a0I sp n sG0 sG1 sG2 sG3 lo := rfl
        rw [htree1]
        unfold evalBinQuad evalBinShared
        rw [hub0, Option.bind_some]
        unfold evalBinQuadWithUniv at hq
        simpa only [forceHighQuadSInt_eq] using hq
      | cons x1 xs2 =>
        set xs := x0 :: x1 :: xs2
        have hstep :
            evalHighBinsSlice (evalBinQuadWithUniv a0I sp n sG0 sG1 sG2 sG3)
              (fuel' + 1) xs.length (xs ++ rest) =
            Option.bind
              (evalHighBinsSlice (evalBinQuadWithUniv a0I sp n sG0 sG1 sG2 sG3)
                fuel' (Nat.div xs.length 2) (xs ++ rest)) fun lr =>
            Option.bind
              (evalHighBinsSlice (evalBinQuadWithUniv a0I sp n sG0 sG1 sG2 sG3)
                fuel' (Nat.sub xs.length (Nat.div xs.length 2)) lr.2) fun rr =>
              forceHighQuadSInt (addQuadSInt lr.1 rr.1) fun s => some (s, rr.2) := rfl
        rw [hstep] at h
        obtain ⟨lr, hL, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨rr, hR, hout⟩ := Option.bind_eq_some_iff.mp h
        rw [forceHighQuadSInt_eq] at hout
        injection hout with hout'
        subst hout'
        set half := Nat.div xs.length 2
        have hhalf_le : half ≤ xs.length := by
          dsimp [half]; rw [nat_div_def]; omega
        set xsL := xs.take half
        set xsR := xs.drop half
        have hxsL_len : xsL.length = half := List.length_take_of_le hhalf_le
        have hxsR_len : xsR.length = Nat.sub xs.length half := by
          simp [xsR]
        have happ : xs ++ rest = xsL ++ (xsR ++ rest) := by
          rw [← List.append_assoc, List.take_append_drop]
        rw [happ, ← hxsL_len] at hL
        have hxsL_get : ∀ i, (hi : i < xsL.length) → evalUnivBin (lo + i) = some (xsL[i]'hi) := by
          intro i hi
          have hi_xs : i < xs.length := by omega
          simpa [xsL, List.getElem_take] using hxs i hi_xs
        obtain ⟨hlr_rest, hlr_tree⟩ := ih lo xsL (xsR ++ rest) lr hxsL_get hL
        rw [hxsL_len] at hlr_tree
        rw [hlr_rest, ← hxsR_len] at hR
        have hxsR_get :
            ∀ i, (hi : i < xsR.length) →
              evalUnivBin (Nat.add lo half + i) = some (xsR[i]'hi) := by
          intro i hi
          have hi_xs : half + i < xs.length := by
            rw [hxsR_len, nat_sub_def] at hi; omega
          have hidx : Nat.add lo half + i = lo + (half + i) := by
            rw [nat_add_def]; omega
          rw [hidx]
          simpa [xsR, List.getElem_drop] using hxs (half + i) hi_xs
        obtain ⟨hrr_rest, hrr_tree⟩ := ih (Nat.add lo half) xsR rest rr hxsR_get hR
        rw [hxsR_len] at hrr_tree
        refine ⟨hrr_rest, ?_⟩
        have htree_step :
            evalHighBinsTree (evalBinQuad a0I sp n sG0 sG1 sG2 sG3) (fuel' + 1) lo xs.length =
            Option.bind
              (evalHighBinsTree (evalBinQuad a0I sp n sG0 sG1 sG2 sG3) fuel' lo half) fun left =>
            Option.bind
              (evalHighBinsTree (evalBinQuad a0I sp n sG0 sG1 sG2 sG3)
                fuel' (Nat.add lo half) (Nat.sub xs.length half)) fun right =>
              some (addQuadSInt left right) := rfl
        rw [htree_step, hlr_tree, hrr_tree]
        rfl

private theorem checkHighRowTailAndCaps_unpack_n
    {spec : HighStripRowSpec}
    (hn : spec.n = 5 ∨ spec.n = 6 ∨ spec.n = 7 ∨ spec.n = 8 ∨ spec.n = 9 ∨
      spec.n = 15 ∨ spec.n = 16 ∨ spec.n = 17 ∨ spec.n = 18 ∨ spec.n = 19)
    {sG0 sG1 sG2 sG3 : SInt}
    {midSum : SInt × SInt × SInt × SInt}
    (h : checkHighRowTailAndCaps spec sG0 sG1 sG2 sG3 midSum = true) :
    ∃ t0 t1 t2 t3,
      evalTailForSqrtG spec.n sG0 = some t0 ∧
      evalTailForSqrtG spec.n sG1 = some t1 ∧
      evalTailForSqrtG spec.n sG2 = some t2 ∧
      evalTailForSqrtG spec.n sG3 = some t3 ∧
      SInt.ble (SInt.add midSum.1 t0) (DInterval.ofURat spec.cap0).lo = true ∧
      SInt.ble (SInt.add midSum.2.1 t1) (DInterval.ofURat spec.cap1).lo = true ∧
      SInt.ble (SInt.add midSum.2.2.1 t2) (DInterval.ofURat spec.cap2).lo = true ∧
      SInt.ble (SInt.add midSum.2.2.2 t3) (DInterval.ofURat spec.cap3).lo = true := by
  rcases spec with ⟨n, rl, ru, R, cap0, cap1, cap2, cap3⟩
  dsimp only at hn ⊢
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> {
    rcases ht0 : evalTailForSqrtG _ sG0 with _ | t0
    · unfold checkHighRowTailAndCaps at h
      simp (config := { zeta := false, proj := false }) only [ht0] at h; cases h
    rcases ht1 : evalTailForSqrtG _ sG1 with _ | t1
    · unfold checkHighRowTailAndCaps at h
      simp (config := { zeta := false, proj := false }) only [ht0, ht1] at h; cases h
    rcases ht2 : evalTailForSqrtG _ sG2 with _ | t2
    · unfold checkHighRowTailAndCaps at h
      simp (config := { zeta := false, proj := false }) only [ht0, ht1, ht2] at h; cases h
    rcases ht3 : evalTailForSqrtG _ sG3 with _ | t3
    · unfold checkHighRowTailAndCaps at h
      simp (config := { zeta := false, proj := false }) only [ht0, ht1, ht2, ht3] at h; cases h
    unfold checkHighRowTailAndCaps at h
    simp (config := { zeta := false, proj := false }) only [ht0, ht1, ht2, ht3, Bool.and_eq_true] at h
    exact ⟨t0, t1, t2, t3, rfl, rfl, rfl, rfl, h.1.1.1, h.1.1.2, h.1.2, h.2⟩
  }

private theorem checkHighStripRow4Aux_sound
    {ubs : List UnivBinDI} (hubs_len : ubs.length = 512)
    (hubs_get512 : ∀ k (hk : k < 512),
      evalUnivBin k = some (ubs[k]'(by rw [hubs_len]; exact hk)))
    {spec : HighStripRowSpec}
    (hn_range : (5 ≤ spec.n ∧ spec.n ≤ 9) ∨ (15 ≤ spec.n ∧ spec.n ≤ 19))
    (hchk : checkHighStripRow4Aux ubs spec = true)
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hsupp : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ spec.R.toReal)
    (hρ : thirdAbsoluteMoment P ∈ Icc spec.rl.toReal spec.ru.toReal) :
    spec.rl.valid = true ∧ spec.ru.valid = true ∧ spec.R.valid = true ∧
      spec.cap0.valid = true ∧ spec.cap1.valid = true ∧
      spec.cap2.valid = true ∧ spec.cap3.valid = true ∧
      1 ≤ spec.rl.toReal ∧ spec.rl.toReal ≤ spec.ru.toReal ∧
      fourierHighIntegral P spec.n ≤ spec.cap0.toReal ∧
      (|thirdSignedMoment P| ≤ 31 / 50 → fourierHighIntegral P spec.n ≤ spec.cap1.toReal) ∧
      (|thirdSignedMoment P| ≤ 14 / 25 → fourierHighIntegral P spec.n ≤ spec.cap2.toReal) ∧
      (|thirdSignedMoment P| ≤ 9 / 20 → fourierHighIntegral P spec.n ≤ spec.cap3.toReal) := by
  have hubs_get : ∀ i, (hi : i < ubs.length) → evalUnivBin i = some (ubs[i]'hi) := by
    intro i hi
    exact hubs_get512 i (hubs_len ▸ hi)
  unfold checkHighStripRow4Aux at hchk
  simp (config := { zeta := false, proj := false }) only [Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨hn_ble, hru_le3⟩, hc0_v⟩, hc1_v⟩, hc2_v⟩, hc3_v⟩, hbody⟩
  have hn2 : 2 ≤ spec.n := Nat.le_of_ble_eq_true hn_ble
  rcases ha0_eq : DInterval.profileA0Checked with _ | a0I
  · rw [ha0_eq] at hbody; cases hbody
  rw [ha0_eq] at hbody
  rcases hsp_eq : computeStripParamsChecked spec.rl spec.ru spec.R with _ | sp
  · rw [hsp_eq] at hbody; cases hbody
  rw [hsp_eq] at hbody
  dsimp (config := { zeta := false, proj := false }) only at hbody
  replace hbody := (forceHighDI_eq a0I _).symm.trans hbody
  replace hbody := (forceHighStripParams_eq sp _).symm.trans hbody
  rcases hsG0_eq : computeBucketSqrtG sp.gModHi ⟨10, 1⟩ with _ | sG0
  · simp (config := { zeta := false, proj := false }) only [hsG0_eq] at hbody; cases hbody
  simp (config := { zeta := false, proj := false }) only [hsG0_eq] at hbody
  rcases hsG1_eq : computeBucketSqrtG sp.gModHi ⟨961, 2500⟩ with _ | sG1
  · simp (config := { zeta := false, proj := false }) only [hsG1_eq] at hbody; cases hbody
  simp (config := { zeta := false, proj := false }) only [hsG1_eq] at hbody
  rcases hsG2_eq : computeBucketSqrtG sp.gModHi ⟨196, 625⟩ with _ | sG2
  · simp (config := { zeta := false, proj := false }) only [hsG2_eq] at hbody; cases hbody
  simp (config := { zeta := false, proj := false }) only [hsG2_eq] at hbody
  rcases hsG3_eq : computeBucketSqrtG sp.gModHi ⟨81, 400⟩ with _ | sG3
  · simp (config := { zeta := false, proj := false }) only [hsG3_eq] at hbody; cases hbody
  simp (config := { zeta := false, proj := false }) only [hsG3_eq] at hbody
  generalize hfuel : (10 : Nat) = fuelBins at hbody
  clear hfuel
  rcases hslice_eq : evalHighBinsSlice (evalBinQuadWithUniv a0I sp spec.n sG0 sG1 sG2 sG3)
      fuelBins 512 ubs with _ | ⟨midSum, remUbs⟩
  · simp (config := { zeta := false, proj := false }) only [hslice_eq] at hbody; cases hbody
  simp (config := { zeta := false, proj := false }) only [hslice_eq] at hbody
  have hslice_prep :
      evalHighBinsSlice (evalBinQuadWithUniv a0I sp spec.n sG0 sG1 sG2 sG3)
        fuelBins ubs.length (ubs ++ []) = some (midSum, remUbs) := by
    rw [hubs_len, List.append_nil]
    exact hslice_eq
  have htree_eq :
      evalHighBinsTree (evalBinQuad a0I sp spec.n sG0 sG1 sG2 sG3)
        fuelBins 0 512 = some midSum := by
    have htr := (evalHighBinsSlice_implies_tree a0I sp spec.n sG0 sG1 sG2 sG3
      fuelBins 0 ubs [] (midSum, remUbs)
      (fun i hi => by rw [Nat.zero_add]; exact hubs_get i hi)
      hslice_prep).2
    rw [hubs_len] at htr
    exact htr
  have hn_cases : spec.n = 5 ∨ spec.n = 6 ∨ spec.n = 7 ∨ spec.n = 8 ∨ spec.n = 9 ∨
      spec.n = 15 ∨ spec.n = 16 ∨ spec.n = 17 ∨ spec.n = 18 ∨ spec.n = 19 := by omega
  obtain ⟨t0, t1, t2, t3, ht0_eq, ht1_eq, ht2_eq, ht3_eq, hb0, hb1, hb2, hb3⟩ :=
    checkHighRowTailAndCaps_unpack_n hn_cases hbody
  have ha0_mem := (DInterval.mem_profileA0Checked ha0_eq).1
  have hsp_s := computeStripParamsChecked_sound hsp_eq
  -- Extract `.valid` of `rl, ru, R` from `computeStripParamsChecked`:
  have hhdr : spec.rl.valid = true ∧ spec.ru.valid = true ∧ spec.R.valid = true := by
    unfold computeStripParamsChecked at hsp_eq
    obtain ⟨hg, _⟩ := guard_cond_eq_some hsp_eq
    simp only [Bool.and_eq_true] at hg
    exact ⟨hg.1.1.1.1, hg.1.1.1.2, URat.valid_of_pos hg.1.1.2⟩
  have hgMod0 := hsp_s.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hgMod_le := hsp_s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨hG0_nn, hsG0_s⟩ := computeBucketSqrtG_sound (by decide) hgMod0 hgMod_le hsG0_eq
  obtain ⟨hG1_nn, hsG1_s⟩ := computeBucketSqrtG_sound (by decide) hgMod0 hgMod_le hsG1_eq
  obtain ⟨hG2_nn, hsG2_s⟩ := computeBucketSqrtG_sound (by decide) hgMod0 hgMod_le hsG2_eq
  obtain ⟨hG3_nn, hsG3_s⟩ := computeBucketSqrtG_sound (by decide) hgMod0 hgMod_le hsG3_eq
  -- Unpack `evalBinQuad`:
  have hbin_unpack : ∀ k q,
      evalBinQuad a0I sp spec.n sG0 sG1 sG2 sG3 k = some q →
      ∃ sh, evalBinShared a0I sp spec.n k = some sh ∧
        evalBinForSqrtG spec.n sh sG0 = some q.1 ∧
        evalBinForSqrtG spec.n sh sG1 = some q.2.1 ∧
        evalBinForSqrtG spec.n sh sG2 = some q.2.2.1 ∧
        evalBinForSqrtG spec.n sh sG3 = some q.2.2.2 := by
    intro k q hq
    unfold evalBinQuad at hq
    obtain ⟨sh, hsh, hq⟩ := Option.bind_eq_some_iff.mp hq
    obtain ⟨c0, hc0, hq⟩ := Option.bind_eq_some_iff.mp hq
    obtain ⟨c1, hc1, hq⟩ := Option.bind_eq_some_iff.mp hq
    obtain ⟨c2, hc2, hq⟩ := Option.bind_eq_some_iff.mp hq
    obtain ⟨c3, hc3, hq⟩ := Option.bind_eq_some_iff.mp hq
    injection hq with hq_eq
    subst hq_eq
    exact ⟨sh, hsh, hc0, hc1, hc2, hc3⟩
  obtain ⟨caps0, hcaps0, hmid0⟩ := evalHighBinsTree_sound (proj := fun q => q.1)
    rfl (fun _ _ => rfl)
    (fun k q hq => by
      obtain ⟨sh, hsh, hc0, _, _, _⟩ := hbin_unpack k q hq
      exact evalBinForSqrtG_sound ha0_mem hsp_eq hn2 hsh hG0_nn hsG0_s hc0)
    fuelBins 0 512 midSum htree_eq
  obtain ⟨caps1, hcaps1, hmid1⟩ := evalHighBinsTree_sound (proj := fun q => q.2.1)
    rfl (fun _ _ => rfl)
    (fun k q hq => by
      obtain ⟨sh, hsh, _, hc1, _, _⟩ := hbin_unpack k q hq
      exact evalBinForSqrtG_sound ha0_mem hsp_eq hn2 hsh hG1_nn hsG1_s hc1)
    fuelBins 0 512 midSum htree_eq
  obtain ⟨caps2, hcaps2, hmid2⟩ := evalHighBinsTree_sound (proj := fun q => q.2.2.1)
    rfl (fun _ _ => rfl)
    (fun k q hq => by
      obtain ⟨sh, hsh, _, _, hc2, _⟩ := hbin_unpack k q hq
      exact evalBinForSqrtG_sound ha0_mem hsp_eq hn2 hsh hG2_nn hsG2_s hc2)
    fuelBins 0 512 midSum htree_eq
  obtain ⟨caps3, hcaps3, hmid3⟩ := evalHighBinsTree_sound (proj := fun q => q.2.2.2)
    rfl (fun _ _ => rfl)
    (fun k q hq => by
      obtain ⟨sh, hsh, _, _, _, hc3⟩ := hbin_unpack k q hq
      exact evalBinForSqrtG_sound ha0_mem hsp_eq hn2 hsh hG3_nn hsG3_s hc3)
    fuelBins 0 512 midSum htree_eq
  refine ⟨hhdr.1, hhdr.2.1, hhdr.2.2, hc0_v, hc1_v, hc2_v, hc3_v, hsp_s.1, hsp_s.2.1,
    ?_, ?_, ?_, ?_⟩
  · have hru3 : spec.ru.toReal ≤ 3 := by
      simpa [URat.toReal] using URat.toReal_le_of_leVal hhdr.2.1 (by decide) hru_le3
    have hγ3 : |thirdSignedMoment P| ≤ 3 :=
      (abs_thirdSignedMoment_le_thirdAbsoluteMoment P).trans (hρ.2.trans hru3)
    have hsq : thirdSignedMoment P ^ 2 ≤ (⟨10, 1⟩ : URat).toReal := by
      have hp := pow_le_pow_left₀ (abs_nonneg _) hγ3 2
      rw [sq_abs] at hp
      exact hp.trans (by unfold URat.toReal; norm_num)
    exact single_bucket_high_sound hP hn2 hsupp hρ hsq hc0_v ha0_mem hsp_eq
      hG0_nn hsG0_s hcaps0 hmid0 ht0_eq hb0
  · intro hγ
    have hsq : thirdSignedMoment P ^ 2 ≤ (⟨961, 2500⟩ : URat).toReal := by
      have hp := pow_le_pow_left₀ (abs_nonneg _) hγ 2
      rw [sq_abs] at hp
      exact hp.trans (by unfold URat.toReal; norm_num)
    exact single_bucket_high_sound hP hn2 hsupp hρ hsq hc1_v ha0_mem hsp_eq
      hG1_nn hsG1_s hcaps1 hmid1 ht1_eq hb1
  · intro hγ
    have hsq : thirdSignedMoment P ^ 2 ≤ (⟨196, 625⟩ : URat).toReal := by
      have hp := pow_le_pow_left₀ (abs_nonneg _) hγ 2
      rw [sq_abs] at hp
      exact hp.trans (by unfold URat.toReal; norm_num)
    exact single_bucket_high_sound hP hn2 hsupp hρ hsq hc2_v ha0_mem hsp_eq
      hG2_nn hsG2_s hcaps2 hmid2 ht2_eq hb2
  · intro hγ
    have hsq : thirdSignedMoment P ^ 2 ≤ (⟨81, 400⟩ : URat).toReal := by
      have hp := pow_le_pow_left₀ (abs_nonneg _) hγ 2
      rw [sq_abs] at hp
      exact hp.trans (by unfold URat.toReal; norm_num)
    exact single_bucket_high_sound hP hn2 hsupp hρ hsq hc3_v ha0_mem hsp_eq
      hG3_nn hsG3_s hcaps3 hmid3 ht3_eq hb3

/-- Soundness of `checkHighStripRow4` on `15 ≤ spec.n ≤ 19`: certifies all 4 `|γ|`-bucket caps on
`fourierHighIntegral P spec.n` simultaneously for any `StandardizedLaw P` supported in `[-R, R]`
with `thirdAbsoluteMoment P ∈ [rl, ru]`. -/
theorem checkHighStripRow4_sound_15_to_19 {spec : HighStripRowSpec}
    (hn1519 : 15 ≤ spec.n ∧ spec.n ≤ 19)
    (hchk : checkHighStripRow4 spec = true)
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hsupp : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ spec.R.toReal)
    (hρ : thirdAbsoluteMoment P ∈ Icc spec.rl.toReal spec.ru.toReal) :
    spec.rl.valid = true ∧ spec.ru.valid = true ∧ spec.R.valid = true ∧
      spec.cap0.valid = true ∧ spec.cap1.valid = true ∧
      spec.cap2.valid = true ∧ spec.cap3.valid = true ∧
      1 ≤ spec.rl.toReal ∧ spec.rl.toReal ≤ spec.ru.toReal ∧
      fourierHighIntegral P spec.n ≤ spec.cap0.toReal ∧
      (|thirdSignedMoment P| ≤ 31 / 50 → fourierHighIntegral P spec.n ≤ spec.cap1.toReal) ∧
      (|thirdSignedMoment P| ≤ 14 / 25 → fourierHighIntegral P spec.n ≤ spec.cap2.toReal) ∧
      (|thirdSignedMoment P| ≤ 9 / 20 → fourierHighIntegral P spec.n ≤ spec.cap3.toReal) :=
  checkHighStripRow4Aux_sound univHighBins512_length univHighBins512_getElem
    (Or.inr hn1519) hchk hP hsupp hρ

/-- Complete soundness of `checkHighStripRow4`: certifies all 4 `|γ|`-bucket caps on
`fourierHighIntegral P spec.n` simultaneously for any `StandardizedLaw P` supported in `[-R, R]`
with `thirdAbsoluteMoment P ∈ [rl, ru]` and `spec.n ∈ {5, 6, 7, 8, 9}`. -/
theorem checkHighStripRow4_sound {spec : HighStripRowSpec}
    (hn59 : 5 ≤ spec.n ∧ spec.n ≤ 9)
    (hchk : checkHighStripRow4 spec = true)
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hsupp : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ spec.R.toReal)
    (hρ : thirdAbsoluteMoment P ∈ Icc spec.rl.toReal spec.ru.toReal) :
    spec.rl.valid = true ∧ spec.ru.valid = true ∧ spec.R.valid = true ∧
      spec.cap0.valid = true ∧ spec.cap1.valid = true ∧
      spec.cap2.valid = true ∧ spec.cap3.valid = true ∧
      1 ≤ spec.rl.toReal ∧ spec.rl.toReal ≤ spec.ru.toReal ∧
      fourierHighIntegral P spec.n ≤ spec.cap0.toReal ∧
      (|thirdSignedMoment P| ≤ 31 / 50 → fourierHighIntegral P spec.n ≤ spec.cap1.toReal) ∧
      (|thirdSignedMoment P| ≤ 14 / 25 → fourierHighIntegral P spec.n ≤ spec.cap2.toReal) ∧
      (|thirdSignedMoment P| ≤ 9 / 20 → fourierHighIntegral P spec.n ≤ spec.cap3.toReal) :=
  checkHighStripRow4Aux_sound univHighBins512_length univHighBins512_getElem
    (Or.inl hn59) hchk hP hsupp hρ

end

end BerryEsseen
