module

public import BerryEsseen.Certificates.FiveToNineCellTransCerts
public import BerryEsseen.Certificates.FiveToNineHighCerts
public import BerryEsseen.Certificates.Data.FiveToNineHighRowChecks
public import BerryEsseen.Probability.FiveToNineDefectAndFourier

/-!
# Soundness of Refinement, LP Dual, High-Table, Fourier & Defect Cap Evaluators (`n = 5..9`)

Proves real-arithmetic soundness for Sections 3, 4, and 5 of `FiveToNineCellDefs.lean`:
1. `convexQuadMinLoDI`, `vBounds5To9DI`, `v1m2vBounds5To9DI`, `vp1m2pBounds5To9DI`,
   `bernoulliDefectSqLb5To9DI`, `inwardConcaveMinLo5To9DI`.
2. `coupledTangentRhoExcessLo5To9DI`, `defectRectLbAndHpConstLo5To9DI`,
   `coupledDefectExcessLo5To9DI`, `evalRect2dDualHi5To9DI`, `checkRect2dFarkas5To9DI`.
3. `betaBounds5To9DI`, `selectRAndIhigh5To9DI`, `cellKFsF5To9DI`, `rawCapBoxWithJ5To9DI`,
   `checkRect2dTree5To9DI`.
4. `computeMuBoxAndHalfplanes5To9DI`, `evalRhoBoundsFromDual5To9DI`,
   `evalGammaBoundsFromDual5To9DI`, and `verifyRefineSteps5To9DI`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace BerryEsseen

/-! ## 1. Tight Constant Enclosures and Interval Monotonicity Helpers -/

@[simp] theorem SInt.ble_iff (a b : SInt) : SInt.ble a b = true ↔ a.toReal ≤ b.toReal :=
  SInt.ble_iff_toReal_le a b

@[simp] theorem SInt.blt_iff (a b : SInt) : SInt.blt a b = true ↔ a.toReal < b.toReal :=
  SInt.blt_iff_toReal_lt a b

private theorem sint_toReal_of_neg_false {s : SInt} (h : (!s.neg) = true) :
    s.toReal = (s.mag : ℝ) / (2 : ℝ) ^ 60 := by
  rcases s with ⟨ng, mg⟩
  cases ng
  · exact sint_false_toReal mg
  · simp at h

/-- Exact rational `σ_lo = 31622776601 / 10^10 ∈ [3, √10]` enclosed by `sigmaLo5To9I`. -/
def sigmaLo5To9Real : ℝ := 31622776601 / 10000000000

theorem sigmaLo5To9I_mem : sigmaLo5To9I.mem sigmaLo5To9Real := by
  simpa [sigmaLo5To9I, sigmaLo5To9Real, URat.toReal] using
    (DInterval.mem_ofURat (q := ⟨31622776601, 10000000000⟩) (by decide))

theorem sigmaLo5To9Real_bounds : 3 ≤ sigmaLo5To9Real ∧ sigmaLo5To9Real ≤ Real.sqrt 10 :=
  ⟨by unfold sigmaLo5To9Real; norm_num, sigmaLo_lt_sqrt10.le⟩

theorem sigmaHi5To9I_lo_ge_sqrt10 : Real.sqrt 10 ≤ sigmaHi5To9I.lo.toReal := by
  have hlo : (316227766019 / 100000000000 : ℝ) ≤ sigmaHi5To9I.lo.toReal := by
    have hval : sigmaHi5To9I.lo = ⟨false, 3645857917982403576⟩ := rfl
    rw [hval, sint_false_toReal]
    norm_num
  have hsq : Real.sqrt 10 < (316227766019 / 100000000000 : ℝ) :=
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  exact hsq.le.trans hlo

theorem sqrt3_mem_s3I :
    (⟨sqrt3Lo5To9I.lo, sqrt3Hi5To9I.hi⟩ : DInterval).mem (Real.sqrt 3) := by
  have hlo_m : sqrt3Lo5To9I.lo.toReal ≤ 17320508075 / 10000000000 := by
    simpa [sqrt3Lo5To9I, URat.toReal] using
      (DInterval.mem_ofURat (q := ⟨17320508075, 10000000000⟩) (by decide)).1
  have hhi_m : (17320508076 / 10000000000 : ℝ) ≤ sqrt3Hi5To9I.hi.toReal := by
    simpa [sqrt3Hi5To9I, URat.toReal] using
      (DInterval.mem_ofURat (q := ⟨17320508076, 10000000000⟩) (by decide)).2
  have hs_lo : (17320508075 / 10000000000 : ℝ) < Real.sqrt 3 :=
    Real.lt_sqrt_of_sq_lt (by norm_num)
  exact ⟨hlo_m.trans hs_lo.le, sqrt3_lt_17320508076.le.trans hhi_m⟩

theorem ceHi5To9I_lo_ge : esseenConstant ≤ ceHi5To9I.lo.toReal := by
  have hlo : (40973219 / 100000000 : ℝ) ≤ ceHi5To9I.lo.toReal := by
    have hval : ceHi5To9I.lo = ⟨false, 472389064509873546⟩ := rfl
    rw [hval, sint_false_toReal]
    norm_num
  have hce : esseenConstant < (40973219 / 100000000 : ℝ) := by
    unfold esseenConstant
    have hden : 0 < 6 * Real.sqrt (2 * Real.pi) := by positivity
    rw [div_lt_iff₀ hden]
    have hsq_pi : Real.sqrt (2 * Real.pi) ^ 2 = 2 * Real.pi := Real.sq_sqrt (by positivity)
    have hpi : (3141592653589793 / 1000000000000000 : ℝ) < Real.pi := by
      linarith [Real.pi_gt_d20]
    have hrhs :
        (3 + Real.sqrt 10) ^ 2 <
          ((40973219 / 100000000 : ℝ) * (6 * Real.sqrt (2 * Real.pi))) ^ 2 := by
      calc
        (3 + Real.sqrt 10) ^ 2 < (3 + (31622776602 / 10000000000 : ℝ)) ^ 2 := by
          have : 0 ≤ 3 + Real.sqrt 10 := by positivity
          nlinarith [sqrt10_lt_sigmaHi]
        _ < (40973219 / 100000000 : ℝ) ^ 2 * 36 *
              (2 * (3141592653589793 / 1000000000000000 : ℝ)) := by norm_num
        _ < (40973219 / 100000000 : ℝ) ^ 2 * 36 * (2 * Real.pi) := by gcongr
        _ = ((40973219 / 100000000 : ℝ) * (6 * Real.sqrt (2 * Real.pi))) ^ 2 := by
          rw [mul_pow, mul_pow, hsq_pi]; ring
    have hp1 : 0 ≤ 3 + Real.sqrt 10 := by positivity
    have hp2 : 0 ≤ (40973219 / 100000000 : ℝ) * (6 * Real.sqrt (2 * Real.pi)) := by positivity
    nlinarith
  exact hce.le.trans hlo

theorem phi0Lo5To9I_hi_le : phi0Lo5To9I.hi.toReal ≤ gaussianPDFReal 0 1 0 := by
  have hhi : phi0Lo5To9I.hi.toReal ≤ (3989422801 / 10000000000 : ℝ) := by
    have hval : phi0Lo5To9I.hi = ⟨false, 459949133708886037⟩ := rfl
    rw [hval, sint_false_toReal]
    norm_num
  have hphi : (3989422801 / 10000000000 : ℝ) < gaussianPDFReal 0 1 0 := by
    rw [gaussianPDFReal_zero_eq, lt_div_iff₀ (Real.sqrt_pos.mpr (by positivity))]
    have hsq : Real.sqrt (2 * Real.pi) ^ 2 = 2 * Real.pi := Real.sq_sqrt (by positivity)
    have hnn : 0 ≤ Real.sqrt (2 * Real.pi) := Real.sqrt_nonneg _
    have hpi : Real.pi < (3141592653589794 / 1000000000000000 : ℝ) := by
      linarith [Real.pi_lt_d20]
    have hprod : ((3989422801 / 10000000000 : ℝ) * Real.sqrt (2 * Real.pi)) ^ 2 < 1 := by
      calc
        ((3989422801 / 10000000000 : ℝ) * Real.sqrt (2 * Real.pi)) ^ 2 =
            (3989422801 / 10000000000 : ℝ) ^ 2 * (2 * Real.pi) := by rw [mul_pow, hsq]
        _ < (3989422801 / 10000000000 : ℝ) ^ 2 *
              (2 * (3141592653589794 / 1000000000000000 : ℝ)) := by gcongr
        _ < 1 := by norm_num
    nlinarith
  exact hhi.trans hphi.le

theorem twoDivPiHi5To9I_hi_ge : 2 / Real.pi ≤ twoDivPiHi5To9I.hi.toReal := by
  have hm := DInterval.mem_ofURat (q := ⟨63661978, 100000000⟩) (by decide)
  exact two_div_pi_lt_63661978.le.trans (by simpa [twoDivPiHi5To9I, URat.toReal] using hm.2)

theorem sqrtN5To9I_mem {n : Nat} (hn5 : 5 ≤ n) (hn9 : n ≤ 9) :
    (sqrtN5To9I n).mem (Real.sqrt (n : ℝ)) := by
  obtain ⟨hvL, hvH, _, hL, hH⟩ := fiveToNineSqrt_bounds hn5 hn9
  unfold sqrtN5To9I
  exact ⟨(DInterval.mem_ofURat hvL).1.trans hL, hH.trans (DInterval.mem_ofURat hvH).2⟩

theorem mulNonnegIccLoDI_le_ite {qLo qHi yLo : SInt} {ql qu y : ℝ}
    (hql0 : 0 ≤ ql) (hord : ql ≤ qu)
    (hlo : qLo.toReal ≤ ql) (hhi : qu ≤ qHi.toReal) (hy : yLo.toReal ≤ y) :
    (mulNonnegIccLoDI qLo qHi yLo).toReal ≤ (if 0 ≤ y then ql else qu) * y := by
  split_ifs with hy0
  · exact mulNonnegIccLoDI_le hql0 ⟨hlo, hord.trans hhi⟩ hy
  · exact mulNonnegIccLoDI_le (hql0.trans hord) ⟨hlo.trans hord, hhi⟩ hy

theorem le_mulNonnegIccHiDI_ite {qLo qHi yHi : SInt} {ql qu y : ℝ}
    (hql0 : 0 ≤ ql) (hord : ql ≤ qu)
    (hlo : qLo.toReal ≤ ql) (hhi : qu ≤ qHi.toReal) (hy : y ≤ yHi.toReal) :
    (if 0 ≤ y then ql else qu) * y ≤ (mulNonnegIccHiDI qLo qHi yHi).toReal := by
  have hle_ql : (if 0 ≤ y then ql else qu) * y ≤ ql * y := by
    split_ifs with hy0
    · exact le_rfl
    · nlinarith
  exact hle_ql.trans (le_mulNonnegIccHiDI hql0 ⟨hlo, hord.trans hhi⟩ hy)

/-- `DInterval` bounded in `[0, 1]` preserves `0 ≤ vmI.lo.toReal` under midpoint multiplication. -/
def UnitIntervalDI (d : DInterval) : Prop :=
  d.lo.neg = false ∧ d.hi.neg = false ∧ d.lo.mag ≤ d.hi.mag ∧ d.hi.mag ≤ prawitzGridScale

theorem ofURat_unitIntervalDI {q : URat} (hv : q.valid = true)
    (hle1 : URat.leVal q ⟨1, 1⟩ = true) : UnitIntervalDI (DInterval.ofURat q) := by
  have hd : 1 ≤ q.den := Nat.le_of_ble_eq_true hv
  have hnum : q.num * 1 ≤ 1 * q.den := Nat.le_of_ble_eq_true hle1
  unfold UnitIntervalDI DInterval.ofURat
  refine ⟨rfl, rfl, Nat.div_le_div_right (Nat.le_add_left _ _), ?_⟩
  change ((q.den - 1) + prawitzGridScale * q.num) / q.den ≤ prawitzGridScale
  have h1 : (q.den - 1) + prawitzGridScale * q.num < prawitzGridScale * q.den + q.den := by
    have : prawitzGridScale * q.num ≤ prawitzGridScale * q.den :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by omega)).mpr (by
    simpa [Nat.succ_mul] using h1))

theorem vmI_lo_nonneg_of_unitIntervalDI {plI puI : DInterval}
    (hpl : UnitIntervalDI plI) (hpu : UnitIntervalDI puI) :
    let pmI := DInterval.divNat (DInterval.add plI puI) 2
    let qmI := DInterval.sub (DInterval.ofNat 1) pmI
    0 ≤ (DInterval.mul pmI qmI).lo.toReal := by
  rcases plI with ⟨⟨plln, pllm⟩, ⟨plhn, plhm⟩⟩
  rcases puI with ⟨⟨puln, pulm⟩, ⟨puhn, puhm⟩⟩
  rcases hpl with ⟨rfl, rfl, hplo_hi, hplm⟩
  rcases hpu with ⟨rfl, rfl, hpulo_hi, hpum⟩
  dsimp only at hplo_hi hplm hpulo_hi hpum ⊢
  set pmI := DInterval.divNat (DInterval.add ⟨⟨false, pllm⟩, ⟨false, plhm⟩⟩ ⟨⟨false, pulm⟩, ⟨false, puhm⟩⟩) 2
  set qmI := DInterval.sub (DInterval.ofNat 1) pmI
  have hpm_neg : pmI.lo.neg = false ∧ pmI.hi.neg = false := ⟨rfl, rfl⟩
  have hpm_hi_le : pmI.hi.mag ≤ Nat.mul prawitzGridScale 1 := by
    change ((plhm + puhm) + 1) / 2 ≤ prawitzGridScale * 1; omega
  have hpm_lo_le : pmI.lo.mag ≤ Nat.mul prawitzGridScale 1 := by
    change (pllm + pulm) / 2 ≤ prawitzGridScale * 1; omega
  have hqm_lo_neg : qmI.lo.neg = false := by
    have hb : Nat.ble pmI.hi.mag (Nat.mul prawitzGridScale 1) = true := Nat.ble_eq.mpr hpm_hi_le
    change (if Nat.ble pmI.hi.mag (Nat.mul prawitzGridScale 1) then
      (⟨false, Nat.sub (Nat.mul prawitzGridScale 1) pmI.hi.mag⟩ : SInt)
    else ⟨true, Nat.sub pmI.hi.mag (Nat.mul prawitzGridScale 1)⟩).neg = false
    rw [hb]; simp only [↓reduceIte]
  have hqm_hi_neg : qmI.hi.neg = false := by
    have hb : Nat.ble pmI.lo.mag (Nat.mul prawitzGridScale 1) = true := Nat.ble_eq.mpr hpm_lo_le
    change (if Nat.ble pmI.lo.mag (Nat.mul prawitzGridScale 1) then
      (⟨false, Nat.sub (Nat.mul prawitzGridScale 1) pmI.lo.mag⟩ : SInt)
    else ⟨true, Nat.sub pmI.lo.mag (Nat.mul prawitzGridScale 1)⟩).neg = false
    rw [hb]; simp only [↓reduceIte]
  have hmul_lo : (DInterval.mul pmI qmI).lo.neg = false := by
    unfold DInterval.mul
    rw [hpm_neg.1, hpm_neg.2, hqm_lo_neg, hqm_hi_neg]
  rcases hlo : (DInterval.mul pmI qmI).lo with ⟨ln, lm⟩
  rw [hlo] at hmul_lo; dsimp at hmul_lo; subst hmul_lo
  rw [sint_false_toReal]; positivity

/-! ## 2. Soundness of Section 3 (`convexQuadMinLoDI` through `checkRect2dFarkas5To9DI`) -/

theorem convexQuadMinLoDI_sound {aI bI slI suI : DInterval} {out : SInt} {A B sl su : ℝ}
    (h : convexQuadMinLoDI aI bI slI suI = some out)
    (ha : aI.mem A) (hb : bI.mem B) (hsl : slI.mem sl) (hsu : suI.mem su) :
    0 < A ∧ out.toReal ≤ convexQuadMinOnIcc A B sl su := by
  unfold convexQuadMinLoDI at h
  obtain ⟨ha_pos_g, h⟩ := guard_cond_eq_some h
  obtain ⟨h24_g, h⟩ := guard_cond_eq_some h
  simp only [forceHighSInt_eq, Option.some.injEq] at h
  subst h
  simp only [Bool.and_eq_true] at h24_g
  rcases h24_g with ⟨h2_g, h4_g⟩
  have hA_pos : 0 < A := ((DInterval.posGuard_iff aI).mp ha_pos_g).trans_le ha.1
  refine ⟨hA_pos, ?_⟩
  have hv1 : (DInterval.add (DInterval.mul aI (DInterval.sq slI)) (DInterval.mul bI slI)).lo.toReal ≤
      A * sl ^ 2 + B * sl :=
    (DInterval.mem_add (DInterval.mem_mul ha (DInterval.mem_sq hsl)) (DInterval.mem_mul hb hsl)).1
  have hv2 : (DInterval.add (DInterval.mul aI (DInterval.sq suI)) (DInterval.mul bI suI)).lo.toReal ≤
      A * su ^ 2 + B * su :=
    (DInterval.mem_add (DInterval.mem_mul ha (DInterval.mem_sq hsu)) (DInterval.mem_mul hb hsu)).1
  have hvEnd : (SInt.min
      (DInterval.add (DInterval.mul aI (DInterval.sq slI)) (DInterval.mul bI slI)).lo
      (DInterval.add (DInterval.mul aI (DInterval.sq suI)) (DInterval.mul bI suI)).lo).toReal ≤
      min (A * sl ^ 2 + B * sl) (A * su ^ 2 + B * su) := by
    rw [SInt.toReal_min]; exact min_le_min hv1 hv2
  have h2a_mem : (DInterval.mulNat 2 aI).mem (2 * A) := by
    simpa using DInterval.mem_mulNat 2 ha
  have h4a_mem : (DInterval.mulNat 4 aI).mem (4 * A) := by
    simpa using DInterval.mem_mulNat 4 ha
  have hxs_mem : (DInterval.mul (DInterval.neg bI) (DInterval.invPos (DInterval.mulNat 2 aI))).mem
      (-B / (2 * A)) := by
    simpa [div_eq_mul_inv] using
      DInterval.mem_mul (DInterval.mem_neg hb) (DInterval.mem_invPos h2_g h2a_mem)
  unfold convexQuadMinOnIcc
  dsimp only
  by_cases hor : (SInt.ble (DInterval.mul (DInterval.neg bI) (DInterval.invPos (DInterval.mulNat 2 aI))).hi slI.lo ||
      SInt.ble suI.hi (DInterval.mul (DInterval.neg bI) (DInterval.invPos (DInterval.mulNat 2 aI))).lo) = true
  · simp only [hor, ↓reduceIte]
    have hnot : ¬ (sl < -B / (2 * A) ∧ -B / (2 * A) < su) := by
      simp only [Bool.or_eq_true, SInt.ble_iff] at hor
      rcases hor with h1 | h2
      · intro hc; linarith [hxs_mem.2, h1, hsl.1, hc.1]
      · intro hc; linarith [hsu.2, h2, hxs_mem.1, hc.2]
    simp only [hnot, ↓reduceIte]; exact hvEnd
  · have hor_f := Bool.eq_false_iff.mpr hor
    simp only [hor_f, Bool.false_eq_true, ↓reduceIte]
    rw [SInt.toReal_min]
    have hvVert : (DInterval.neg (DInterval.divPos (DInterval.sq bI) (DInterval.mulNat 4 aI))).lo.toReal ≤
        A * (-B / (2 * A)) ^ 2 + B * (-B / (2 * A)) := by
      have hm := (DInterval.mem_neg (DInterval.mem_divPos h4_g (DInterval.mem_sq hb) h4a_mem)).1
      have hid : -(B ^ 2 / (4 * A)) = A * (-B / (2 * A)) ^ 2 + B * (-B / (2 * A)) := by
        field_simp [hA_pos.ne']; ring
      exact hm.trans_eq hid
    split_ifs with hmid
    · exact min_le_min hvEnd hvVert
    · exact (min_le_left _ _).trans hvEnd

theorem vBounds5To9DI_sound {plU puU : URat} {plI puI : DInterval} {p : ℝ}
    (hpl_v : plU.valid = true) (hpu_v : puU.valid = true)
    (hpl_m : plI.mem plU.toReal) (hpu_m : puI.mem puU.toReal)
    (hp : p ∈ Icc plU.toReal puU.toReal) :
    let (vI, qlI, quI) := vBounds5To9DI plU puU plI puI
    vI.mem (p * (1 - p)) ∧ qlI.mem (1 - puU.toReal) ∧ quI.mem (1 - plU.toReal) ∧
      vI.hi.toReal ≤ (DInterval.ofURat ⟨1, 4⟩).hi.toReal := by
  unfold vBounds5To9DI
  dsimp only
  have h1 : (DInterval.ofNat 1).mem (1 : ℝ) := by simpa using DInterval.mem_ofNat 1
  have hql : (DInterval.sub (DInterval.ofNat 1) puI).mem (1 - puU.toReal) :=
    DInterval.mem_sub h1 hpu_m
  have hqu : (DInterval.sub (DInterval.ofNat 1) plI).mem (1 - plU.toReal) :=
    DInterval.mem_sub h1 hpl_m
  have hvPl : (DInterval.mul plI (DInterval.sub (DInterval.ofNat 1) plI)).mem
      (plU.toReal * (1 - plU.toReal)) := DInterval.mem_mul hpl_m hqu
  have hvPu : (DInterval.mul puI (DInterval.sub (DInterval.ofNat 1) puI)).mem
      (puU.toReal * (1 - puU.toReal)) := DInterval.mem_mul hpu_m hql
  have hpq := pq_mem_Icc_of_mem_Icc hp
  have hqtr := DInterval.mem_ofURat (q := ⟨1, 4⟩) (by decide)
  have hqtr_hi : (1 / 4 : ℝ) ≤ (DInterval.ofURat ⟨1, 4⟩).hi.toReal := by
    simpa [URat.toReal] using hqtr.2
  have hpq_qtr : p * (1 - p) ≤ 1 / 4 := by nlinarith [sq_nonneg (p - 1 / 2)]
  refine ⟨⟨?_, ?_⟩, hql, hqu, ?_⟩
  · rw [SInt.toReal_min]
    exact (min_le_min hvPl.1 hvPu.1).trans hpq.1
  · by_cases hstr : (Nat.ble (Nat.mul plU.num 2) plU.den && Nat.ble puU.den (Nat.mul puU.num 2)) = true
    · simp only [hstr, ↓reduceIte]
      exact hpq_qtr.trans hqtr_hi
    · have hstr_f := Bool.eq_false_iff.mpr hstr
      simp only [hstr_f, Bool.false_eq_true, ↓reduceIte, SInt.toReal_min, SInt.toReal_max]
      refine le_min (hpq_qtr.trans hqtr_hi) ?_
      have hnot_mid : ¬ (plU.toReal ≤ 1 / 2 ∧ 1 / 2 ≤ puU.toReal) := by
        rintro ⟨hm1, hm2⟩
        apply hstr
        simp only [Bool.and_eq_true, Nat.ble_eq]
        have hd1 : (0 : ℝ) < (plU.den : ℝ) := plU.den_pos_of_valid hpl_v
        have hd2 : (0 : ℝ) < (puU.den : ℝ) := puU.den_pos_of_valid hpu_v
        unfold URat.toReal at hm1 hm2
        have hn1 : (plU.num : ℝ) * 2 ≤ (plU.den : ℝ) := by
          have := (div_le_div_iff₀ hd1 (by positivity : (0 : ℝ) < 2)).mp hm1; linarith
        have hn2 : (puU.den : ℝ) ≤ (puU.num : ℝ) * 2 := by
          have := (div_le_div_iff₀ (by positivity : (0 : ℝ) < 2) hd2).mp hm2; linarith
        exact ⟨by exact_mod_cast hn1, by exact_mod_cast hn2⟩
      have hpq2 := hpq.2
      simp only [hnot_mid, ↓reduceIte] at hpq2
      exact hpq2.trans (max_le_max hvPl.2 hvPu.2)
  · split_ifs
    · exact le_rfl
    · rw [SInt.toReal_min]; exact min_le_left _ _

theorem v1m2vBounds5To9DI_sound {vI : DInterval} {v : ℝ}
    (hv_nn : 0 ≤ vI.lo.toReal) (hv_qtr : vI.hi.toReal ≤ 1 / 4) (hv : vI.mem v) :
    (v1m2vBounds5To9DI vI).mem (v * (1 - 2 * v)) := by
  unfold v1m2vBounds5To9DI
  have hb := v_one_sub_two_v_mem_Icc hv_nn hv_qtr ⟨hv.1, hv.2⟩
  have h1 : (DInterval.ofNat 1).mem (1 : ℝ) := by simpa using DInterval.mem_ofNat 1
  have hlo := (DInterval.mem_mul (ptDI_mem_self vI.lo)
    (DInterval.mem_sub h1 (by simpa using DInterval.mem_mulNat 2 (ptDI_mem_self vI.lo)))).1
  have hhi := (DInterval.mem_mul (ptDI_mem_self vI.hi)
    (DInterval.mem_sub h1 (by simpa using DInterval.mem_mulNat 2 (ptDI_mem_self vI.hi)))).2
  exact ⟨hlo.trans hb.1, hb.2.trans hhi⟩

theorem vBounds5To9DI_v1m2v_sound {plU puU : URat} {plI puI : DInterval} {p : ℝ}
    (hpl_v : plU.valid = true) (hpu_v : puU.valid = true)
    (hpl_m : plI.mem plU.toReal) (hpu_m : puI.mem puU.toReal)
    (hp : p ∈ Icc plU.toReal puU.toReal) :
    let (vI, _, _) := vBounds5To9DI plU puU plI puI
    0 ≤ vI.lo.toReal →
      (v1m2vBounds5To9DI vI).mem ((p * (1 - p)) * (1 - 2 * (p * (1 - p)))) := by
  dsimp only
  intro hv_lo
  set vI := (vBounds5To9DI plU puU plI puI).1
  obtain ⟨hv_mem, _, _, hv_hi_le⟩ := vBounds5To9DI_sound hpl_v hpu_v hpl_m hpu_m hp
  change vI.mem (p * (1 - p)) at hv_mem
  change vI.hi.toReal ≤ (DInterval.ofURat ⟨1, 4⟩).hi.toReal at hv_hi_le
  set vu_eff : ℝ := min (1 / 4) vI.hi.toReal
  have hvu_qtr : vu_eff ≤ 1 / 4 := min_le_left _ _
  have hv_in : p * (1 - p) ∈ Icc vI.lo.toReal vu_eff :=
    ⟨hv_mem.1, le_min (by nlinarith [sq_nonneg (p - 1 / 2)]) hv_mem.2⟩
  have hb := v_one_sub_two_v_mem_Icc hv_lo hvu_qtr hv_in
  unfold v1m2vBounds5To9DI
  dsimp only
  have h1 : (DInterval.ofNat 1).mem (1 : ℝ) := by simpa using DInterval.mem_ofNat 1
  have hlo := (DInterval.mem_mul (ptDI_mem_self vI.lo)
    (DInterval.mem_sub h1 (by simpa using DInterval.mem_mulNat 2 (ptDI_mem_self vI.lo)))).1
  have hhi := (DInterval.mem_mul (ptDI_mem_self vI.hi)
    (DInterval.mem_sub h1 (by simpa using DInterval.mem_mulNat 2 (ptDI_mem_self vI.hi)))).2
  refine ⟨hlo.trans hb.1, ?_⟩
  rcases le_or_gt vI.hi.toReal (1 / 4) with hle | hgt
  · have heq : vu_eff = vI.hi.toReal := min_eq_right hle
    rw [heq] at hb
    exact hb.2.trans hhi
  · have hqtr_exact : (DInterval.ofURat ⟨1, 4⟩).hi.toReal = 1 / 4 := by
      have hval : (DInterval.ofURat ⟨1, 4⟩).hi = ⟨false, 288230376151711744⟩ := rfl
      rw [hval, sint_false_toReal]; norm_num
    linarith [hv_hi_le, hqtr_exact]

theorem vp1m2pBounds5To9DI_sound {plI puI : DInterval} {pl pu p : ℝ}
    (hpl0 : 0 ≤ pl) (hpu1 : pu ≤ 1)
    (hpl : plI.mem pl) (hpu : puI.mem pu) (hp : p ∈ Icc pl pu) :
    (vp1m2pBounds5To9DI plI puI).mem (p * (1 - p) * (1 - 2 * p)) := by
  unfold vp1m2pBounds5To9DI
  dsimp only
  have h1 : (DInterval.ofNat 1).mem (1 : ℝ) := by simpa using DInterval.mem_ofNat 1
  have h3 : (DInterval.ofNat 3).mem (3 : ℝ) := by simpa using DInterval.mem_ofNat 3
  have hgPl : (DInterval.mul (DInterval.mul plI (DInterval.sub (DInterval.ofNat 1) plI))
      (DInterval.sub (DInterval.ofNat 1) (DInterval.mulNat 2 plI))).mem
      (pl * (1 - pl) * (1 - 2 * pl)) :=
    DInterval.mem_mul (DInterval.mem_mul hpl (DInterval.mem_sub h1 hpl))
      (DInterval.mem_sub h1 (by simpa using DInterval.mem_mulNat 2 hpl))
  have hgPu : (DInterval.mul (DInterval.mul puI (DInterval.sub (DInterval.ofNat 1) puI))
      (DInterval.sub (DInterval.ofNat 1) (DInterval.mulNat 2 puI))).mem
      (pu * (1 - pu) * (1 - 2 * pu)) :=
    DInterval.mem_mul (DInterval.mem_mul hpu (DInterval.mem_sub h1 hpu))
      (DInterval.mem_sub h1 (by simpa using DInterval.mem_mulNat 2 hpu))
  have hs3 := sqrt3_mem_s3I
  set s3I : DInterval := ⟨sqrt3Lo5To9I.lo, sqrt3Hi5To9I.hi⟩
  have hc1_mem : (DInterval.divNat (DInterval.sub (DInterval.ofNat 3) s3I) 6).mem
      ((3 - Real.sqrt 3) / 6) :=
    DInterval.mem_divNat (DInterval.mem_sub h3 hs3) (by decide)
  have hc2_mem : (DInterval.divNat (DInterval.add (DInterval.ofNat 3) s3I) 6).mem
      ((3 + Real.sqrt 3) / 6) :=
    DInterval.mem_divNat (DInterval.mem_add h3 hs3) (by decide)
  have hns3_mem : (DInterval.divNat (DInterval.neg s3I) 18).mem (-Real.sqrt 3 / 18) :=
    DInterval.mem_divNat (DInterval.mem_neg hs3) (by decide)
  have hps3_mem : (DInterval.divNat s3I 18).mem (Real.sqrt 3 / 18) :=
    DInterval.mem_divNat hs3 (by decide)
  have hb := pq_one_sub_two_p_mem_Icc hpl0 hpu1 hp
  dsimp only at hb
  refine ⟨?_, ?_⟩
  · have hlo0 : (SInt.min
        (DInterval.mul (DInterval.mul plI (DInterval.sub (DInterval.ofNat 1) plI))
          (DInterval.sub (DInterval.ofNat 1) (DInterval.mulNat 2 plI))).lo
        (DInterval.mul (DInterval.mul puI (DInterval.sub (DInterval.ofNat 1) puI))
          (DInterval.sub (DInterval.ofNat 1) (DInterval.mulNat 2 puI))).lo).toReal ≤
        min (pl * (1 - pl) * (1 - 2 * pl)) (pu * (1 - pu) * (1 - 2 * pu)) := by
      rw [SInt.toReal_min]; exact min_le_min hgPl.1 hgPu.1
    by_cases hreal : pl ≤ (3 + Real.sqrt 3) / 6 ∧ (3 + Real.sqrt 3) / 6 ≤ pu
    · simp only [hreal, and_self, ↓reduceIte] at hb
      have hcond_b : (SInt.ble plI.lo (DInterval.divNat (DInterval.add (DInterval.ofNat 3) s3I) 6).hi &&
          SInt.ble (DInterval.divNat (DInterval.add (DInterval.ofNat 3) s3I) 6).lo puI.hi) = true := by
        simp only [Bool.and_eq_true, SInt.ble_iff]
        exact ⟨hpl.1.trans (hreal.1.trans hc2_mem.2), hc2_mem.1.trans (hreal.2.trans hpu.2)⟩
      dsimp only
      simp only [hcond_b, ↓reduceIte]
      rw [SInt.toReal_min, min_comm]
      exact (min_le_min hns3_mem.1 hlo0).trans hb.1
    · simp only [hreal, ↓reduceIte] at hb
      dsimp only
      split_ifs
      · rw [SInt.toReal_min]; exact (min_le_left _ _).trans (hlo0.trans hb.1)
      · exact hlo0.trans hb.1
  · have hhi0 : max (pl * (1 - pl) * (1 - 2 * pl)) (pu * (1 - pu) * (1 - 2 * pu)) ≤
        (SInt.max
          (DInterval.mul (DInterval.mul plI (DInterval.sub (DInterval.ofNat 1) plI))
            (DInterval.sub (DInterval.ofNat 1) (DInterval.mulNat 2 plI))).hi
          (DInterval.mul (DInterval.mul puI (DInterval.sub (DInterval.ofNat 1) puI))
            (DInterval.sub (DInterval.ofNat 1) (DInterval.mulNat 2 puI))).hi).toReal := by
      rw [SInt.toReal_max]; exact max_le_max hgPl.2 hgPu.2
    by_cases hreal : pl ≤ (3 - Real.sqrt 3) / 6 ∧ (3 - Real.sqrt 3) / 6 ≤ pu
    · simp only [hreal, and_self, ↓reduceIte] at hb
      have hcond_b : (SInt.ble plI.lo (DInterval.divNat (DInterval.sub (DInterval.ofNat 3) s3I) 6).hi &&
          SInt.ble (DInterval.divNat (DInterval.sub (DInterval.ofNat 3) s3I) 6).lo puI.hi) = true := by
        simp only [Bool.and_eq_true, SInt.ble_iff]
        exact ⟨hpl.1.trans (hreal.1.trans hc1_mem.2), hc1_mem.1.trans (hreal.2.trans hpu.2)⟩
      dsimp only
      simp only [hcond_b, ↓reduceIte]
      rw [SInt.toReal_max, max_comm]
      exact hb.2.trans (max_le_max hps3_mem.2 hhi0)
    · simp only [hreal, ↓reduceIte] at hb
      dsimp only
      split_ifs
      · rw [SInt.toReal_max]; exact hb.2.trans (hhi0.trans (le_max_left _ _))
      · exact hb.2.trans hhi0

theorem bernoulliDefectSqLb5To9DI_sound {plI puI : DInterval} {pl pu : ℝ}
    (hpl : plI.mem pl) (hpu : puI.mem pu) :
    (bernoulliDefectSqLb5To9DI plI puI).toReal ≤
      min (bernoulliDefectSq sigmaLo5To9Real pl) (bernoulliDefectSq sigmaLo5To9Real pu) -
        (11 / 10 : ℝ) * (pu - pl) ^ 2 := by
  unfold bernoulliDefectSqLb5To9DI
  have h1 : (DInterval.ofNat 1).mem (1 : ℝ) := by simpa using DInterval.mem_ofNat 1
  have h6 : (DInterval.ofNat 6).mem (6 : ℝ) := by simpa using DInterval.mem_ofNat 6
  have hsig := sigmaLo5To9I_mem
  have heval : ∀ {xI : DInterval} {x : ℝ}, xI.mem x →
      (DInterval.mul (DInterval.mul xI (DInterval.sub (DInterval.ofNat 1) xI))
        (DInterval.sub
          (DInterval.add (DInterval.sub sigmaLo5To9I (DInterval.ofNat 1)) (DInterval.mulNat 2 xI))
          (DInterval.mul (DInterval.add (DInterval.mulNat 2 sigmaLo5To9I) (DInterval.ofNat 6))
            (DInterval.mul xI (DInterval.sub (DInterval.ofNat 1) xI))))).lo.toReal ≤
        bernoulliDefectSq sigmaLo5To9Real x := by
    intro xI x hx
    unfold bernoulliDefectSq
    have hv := DInterval.mem_mul hx (DInterval.mem_sub h1 hx)
    have hin := DInterval.mem_sub
      (DInterval.mem_add (DInterval.mem_sub hsig h1) (by simpa using DInterval.mem_mulNat 2 hx))
      (DInterval.mem_mul (DInterval.mem_add (by simpa using DInterval.mem_mulNat 2 hsig) h6) hv)
    exact (DInterval.mem_mul hv hin).1
  have h11_10 : (DInterval.ofURat ⟨11, 10⟩).mem (11 / 10 : ℝ) := by
    simpa [URat.toReal] using DInterval.mem_ofURat (q := ⟨11, 10⟩) (by decide)
  have hpen := (DInterval.mem_mul h11_10 (DInterval.mem_sq (DInterval.mem_sub hpu hpl))).2
  rw [SInt.toReal_sub, SInt.toReal_min]
  have hm := min_le_min (heval hpl) (heval hpu)
  linarith

theorem inwardConcaveMinLo5To9DI_sound {a0lI a0uI a1lI a1uI : DInterval} {a0l a0u a1l a1u : ℝ}
    (ha0l : a0lI.mem a0l) (ha0u : a0uI.mem a0u) (ha1l : a1lI.mem a1l) (ha1u : a1uI.mem a1u) :
    (inwardConcaveMinLo5To9DI a0lI a0uI a1lI a1uI).toReal ≤
      min (min (inwardConcaveF a0l a1l) (inwardConcaveF a0l a1u))
        (min (inwardConcaveF a0u a1l) (inwardConcaveF a0u a1u)) := by
  unfold inwardConcaveMinLo5To9DI
  have hf : ∀ {xI yI : DInterval} {x y : ℝ}, xI.mem x → yI.mem y →
      (DInterval.sub (DInterval.add xI yI)
        (DInterval.add (DInterval.add (DInterval.sq xI) (DInterval.sq yI))
          (DInterval.mul xI yI))).lo.toReal ≤ inwardConcaveF x y := by
    intro xI yI x y hx hy
    have hm := (DInterval.mem_sub (DInterval.mem_add hx hy)
      (DInterval.mem_add (DInterval.mem_add (DInterval.mem_sq hx) (DInterval.mem_sq hy))
        (DInterval.mem_mul hx hy))).1
    exact hm.trans_eq (by unfold inwardConcaveF; ring)
  simp only [SInt.toReal_min]
  exact min_le_min (min_le_min (hf ha0l ha1l) (hf ha0l ha1u))
    (min_le_min (hf ha0u ha1l) (hf ha0u ha1u))

theorem coupledTangentRhoExcessLo5To9DI_sound {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {plI puI vI qlI quI s0lI s0uI s1lI s1uI u0I u1I rcapI : DInterval} {out : SInt}
    {p_l p_u s0l s0u s1l s1u u₀ u₁ r_cap : ℝ}
    (h : coupledTangentRhoExcessLo5To9DI plI puI vI qlI quI s0lI s0uI s1lI s1uI
      u0I u1I rcapI = some out)
    (hunit_pl : UnitIntervalDI plI) (hunit_pu : UnitIntervalDI puI)
    (hpl0 : 0 ≤ p_l) (hpu1 : p_u ≤ 1)
    (hpl_pos : 0 < p_l) (hql_pos : 0 < 1 - p_u)
    (hpl_m : plI.mem p_l) (hpu_m : puI.mem p_u)
    (hql_m : qlI.mem (1 - p_u)) (hqu_m : quI.mem (1 - p_l))
    (hv_lo_nn : 0 ≤ vI.lo.toReal)
    (hv_m : vI.mem ((P (Ioi (0 : ℝ)) : ℝ) * (1 - (P (Ioi (0 : ℝ)) : ℝ))))
    (hp : (P (Ioi (0 : ℝ)) : ℝ) ∈ Icc p_l p_u)
    (hs0l0 : 0 ≤ s0l) (hs0l_m : s0lI.mem s0l) (hs0u_m : s0uI.mem s0u)
    (hs₀ : (∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P) ∈ Icc s0l s0u)
    (hs1l0 : 0 ≤ s1l) (hs1l_m : s1lI.mem s1l) (hs1u_m : s1uI.mem s1u)
    (hs₁ : (∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P) ∈ Icc s1l s1u)
    (hu0_m : u0I.mem u₀) (hU₀ : ∀ᵐ u ∂Mixture.negativeSignNoise P, u ≤ u₀)
    (hu1_m : u1I.mem u₁) (hU₁ : ∀ᵐ u ∂Mixture.positiveSignNoise P, -u₁ ≤ u)
    (hrcap_m : rcapI.mem r_cap) :
    out.toReal ≤ (thirdAbsoluteMoment P - r_cap) * (signScaleH P) ^ 3 := by
  unfold coupledTangentRhoExcessLo5To9DI at h
  obtain ⟨hg1, h⟩ := guard_cond_eq_some h
  obtain ⟨hg2, h⟩ := guard_cond_eq_some h
  obtain ⟨sqXm, hsqXm_eq, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨sqXlo, hsqXlo_eq, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨hsqXlo_pos, h⟩ := guard_cond_eq_some h
  obtain ⟨⟨cConst, b0I, b1I⟩, htan, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨q0, hq0_eq, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨q1, hq1_eq, h⟩ := Option.bind_eq_some_iff.mp h
  simp only [forceHighSInt_eq, Option.some.injEq] at h
  subst h
  simp only [Bool.and_eq_true] at hg1 hg2
  rcases hg1 with ⟨⟨hu0_pg, hu1_pg⟩, hrcap_ng⟩
  rcases hg2 with ⟨hxLo_pg, hxM_ng⟩
  have hu₀_pos : 0 < u₀ := ((DInterval.posGuard_iff u0I).mp hu0_pg).trans_le hu0_m.1
  have hu₁_pos : 0 < u₁ := ((DInterval.posGuard_iff u1I).mp hu1_pg).trans_le hu1_m.1
  have hrcap0 : 0 ≤ rcapI.lo.toReal := (DInterval.nonnegGuard_iff rcapI).mp hrcap_ng
  have hrcap : 0 ≤ r_cap := hrcap0.trans hrcap_m.1
  have h1 : (DInterval.ofNat 1).mem (1 : ℝ) := by simpa using DInterval.mem_ofNat 1
  have h3 : (DInterval.ofNat 3).mem (3 : ℝ) := by simpa using DInterval.mem_ofNat 3
  set pmI := DInterval.divNat (DInterval.add plI puI) 2
  set qmI := DInterval.sub (DInterval.ofNat 1) pmI
  set epI := DInterval.divNat (DInterval.sub puI plI) 2
  set vmI := DInterval.mul pmI qmI
  set vlEff := SInt.min vI.lo vmI.lo
  set s0mI := DInterval.divNat (DInterval.add s0lI s0uI) 2
  set s1mI := DInterval.divNat (DInterval.add s1lI s1uI) 2
  set p_m : ℝ := (p_l + p_u) / 2
  set q_m : ℝ := 1 - p_m
  set ep : ℝ := (p_u - p_l) / 2
  set v_m : ℝ := p_m * q_m
  set s0m : ℝ := (s0l + s0u) / 2
  set s1m : ℝ := (s1l + s1u) / 2
  have hpm_m : pmI.mem p_m := DInterval.mem_divNat (DInterval.mem_add hpl_m hpu_m) (by decide)
  have hqm_m : qmI.mem q_m := DInterval.mem_sub h1 hpm_m
  have hep_m : epI.mem ep := DInterval.mem_divNat (DInterval.mem_sub hpu_m hpl_m) (by decide)
  have hvm_m : vmI.mem v_m := DInterval.mem_mul hpm_m hqm_m
  have hs0m_m : s0mI.mem s0m := DInterval.mem_divNat (DInterval.mem_add hs0l_m hs0u_m) (by decide)
  have hs1m_m : s1mI.mem s1m := DInterval.mem_divNat (DInterval.mem_add hs1l_m hs1u_m) (by decide)
  have hvm_lo_nn : 0 ≤ vmI.lo.toReal := vmI_lo_nonneg_of_unitIntervalDI hunit_pl hunit_pu
  have hvlEff_nn : 0 ≤ vlEff.toReal := by
    dsimp [vlEff]; rw [SInt.toReal_min]; exact le_min hv_lo_nn hvm_lo_nn
  have hv_eff : (P (Ioi (0 : ℝ)) : ℝ) * (1 - (P (Ioi (0 : ℝ)) : ℝ)) ∈ Icc vlEff.toReal vI.hi.toReal := by
    refine ⟨?_, hv_m.2⟩
    dsimp [vlEff]; rw [SInt.toReal_min]; exact (min_le_left _ _).trans hv_m.1
  have hvl_mid : vlEff.toReal ≤ v_m := by
    dsimp [vlEff]; rw [SInt.toReal_min]; exact (min_le_right _ _).trans hvm_m.1
  set xLo := DInterval.add (DInterval.add (ptDI vlEff) (DInterval.mul qlI s0lI)) (DInterval.mul plI s1lI)
  set xHi := DInterval.add (DInterval.add (ptDI vI.hi) (DInterval.mul quI s0uI)) (DInterval.mul puI s1uI)
  set xM := DInterval.add (DInterval.add vmI (DInterval.mul qmI s0mI)) (DInterval.mul pmI s1mI)
  set X_lo : ℝ := vlEff.toReal + (1 - p_u) * s0l + p_l * s1l
  set X_hi : ℝ := vI.hi.toReal + (1 - p_l) * s0u + p_u * s1u
  set X_m : ℝ := v_m + q_m * s0m + p_m * s1m
  have hxLo_m : xLo.mem X_lo :=
    DInterval.mem_add (DInterval.mem_add (ptDI_mem_self vlEff) (DInterval.mem_mul hql_m hs0l_m))
      (DInterval.mem_mul hpl_m hs1l_m)
  have hxHi_m : xHi.mem X_hi :=
    DInterval.mem_add (DInterval.mem_add (ptDI_mem_self vI.hi) (DInterval.mem_mul hqu_m hs0u_m))
      (DInterval.mem_mul hpu_m hs1u_m)
  have hxM_m : xM.mem X_m :=
    DInterval.mem_add (DInterval.mem_add hvm_m (DInterval.mem_mul hqm_m hs0m_m))
      (DInterval.mem_mul hpm_m hs1m_m)
  have hX_pos : 0 < X_lo := ((DInterval.posGuard_iff xLo).mp hxLo_pg).trans_le hxLo_m.1
  have hXm_nn : 0 ≤ X_m := ((DInterval.nonnegGuard_iff xM).mp hxM_ng).trans hxM_m.1
  have hsqXm_m := mem_sqrtCheckedFast5To9 hsqXm_eq hxM_m
  have hsqXlo_m := mem_sqrtCheckedFast5To9 hsqXlo_eq hxLo_m
  have hmain := coupled_tangent_rho_excess_le hP hpl0 hpu1 hp hvlEff_nn hv_eff hvl_mid
    hs0l0 hs₀ hs1l0 hs₁ hu₀_pos hU₀ hu₁_pos hU₁ hrcap hX_pos hql_pos hpl_pos
  unfold tangentRhoConstAndSlopesDI at htan
  obtain ⟨h8_pg, htan⟩ := guard_cond_eq_some htan
  simp only [forceHighSInt_eq, forceHighDI_eq, Option.some.injEq, Prod.mk.injEq] at htan
  rcases htan with ⟨hcC_eq, hb0_eq, hb1_eq⟩
  subst hcC_eq; subst hb0_eq; subst hb1_eq
  set dX_max : ℝ := max |X_hi - X_m| |X_m - X_lo|
  set dXM_s := SInt.max (diAbs5To9 (DInterval.sub xHi xM)).hi (diAbs5To9 (DInterval.sub xM xLo)).hi
  have hdXM_ge : dX_max ≤ dXM_s.toReal := by
    dsimp [dX_max, dXM_s]; rw [SInt.toReal_max]
    exact max_le_max (mem_diAbs5To9 (DInterval.mem_sub hxHi_m hxM_m)).2
      (mem_diAbs5To9 (DInterval.mem_sub hxM_m hxLo_m)).2
  have h8sq_m : (DInterval.mulNat 8 sqXlo).mem (8 * Real.sqrt X_lo) := by
    simpa using DInterval.mem_mulNat 8 hsqXlo_m
  have hremM_m : (DInterval.divPos (DInterval.mulNat 3 (DInterval.sq (ptDI dXM_s)))
      (DInterval.mulNat 8 sqXlo)).mem ((3 * dXM_s.toReal ^ 2) / (8 * Real.sqrt X_lo)) :=
    DInterval.mem_divPos h8_pg
      (by simpa using DInterval.mem_mulNat 3 (DInterval.mem_sq (ptDI_mem_self dXM_s))) h8sq_m
  have hrem_le : (3 / (8 * Real.sqrt X_lo)) * dX_max ^ 2 ≤
      (3 * dXM_s.toReal ^ 2) / (8 * Real.sqrt X_lo) := by
    rw [show (3 / (8 * Real.sqrt X_lo)) * dX_max ^ 2 = (3 * dX_max ^ 2) / (8 * Real.sqrt X_lo) by ring]
    have hd0 : 0 ≤ dX_max := le_max_of_le_left (abs_nonneg _)
    exact div_le_div_of_nonneg_right (by nlinarith [hdXM_ge])
      (mul_pos (by positivity) (Real.sqrt_pos.mpr hX_pos)).le
  have hxm32_m : (DInterval.mul xM sqXm).mem (X_m ^ (3 / 2 : ℝ)) := by
    have hrp : X_m ^ (3 / 2 : ℝ) = X_m * Real.sqrt X_m := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add' hXm_nn (by norm_num),
        Real.rpow_one, Real.sqrt_eq_rpow]
    rw [hrp]; exact DInterval.mem_mul hxM_m hsqXm_m
  have h3h_m : (DInterval.divNat (DInterval.mulNat 3 (DInterval.mul rcapI sqXm)) 2).mem
      ((3 / 2 : ℝ) * r_cap * Real.sqrt X_m) := by
    have hm := DInterval.mem_divNat
      (by simpa using DInterval.mem_mulNat 3 (DInterval.mem_mul hrcap_m hsqXm_m)) (by decide : 0 < 2)
    simpa [show (3 * (r_cap * Real.sqrt X_m)) / (2 : ℝ) = (3 / 2 : ℝ) * r_cap * Real.sqrt X_m by ring] using hm
  have hv1m2v_m : (DInterval.mul vmI (DInterval.sub (DInterval.ofNat 1) (DInterval.mulNat 2 vmI))).mem
      (v_m * (1 - 2 * v_m)) :=
    DInterval.mem_mul hvm_m (DInterval.mem_sub h1 (by simpa using DInterval.mem_mulNat 2 hvm_m))
  have hone2pm_m : (DInterval.sub (DInterval.ofNat 1) (DInterval.mulNat 2 pmI)).mem (1 - 2 * p_m) :=
    DInterval.mem_sub h1 (by simpa using DInterval.mem_mulNat 2 hpm_m)
  have hdv_m : (DInterval.mul (DInterval.sub (DInterval.ofNat 1) (DInterval.mulNat 4 vmI))
      (DInterval.sub (DInterval.ofNat 1) (DInterval.mulNat 2 pmI))).mem
      ((1 - 4 * v_m) * (1 - 2 * p_m)) :=
    DInterval.mem_mul (DInterval.mem_sub h1 (by simpa using DInterval.mem_mulNat 4 hvm_m)) hone2pm_m
  have h3qp_m : (DInterval.mulNat 3 (DInterval.sub qmI pmI)).mem (3 * (q_m - p_m)) := by
    simpa using DInterval.mem_mulNat 3 (DInterval.mem_sub hqm_m hpm_m)
  set c_p_mid := (1 - 4 * v_m) * (1 - 2 * p_m) + (3 * (q_m - p_m) + u₀) * s0m +
      (3 * (q_m - p_m) - u₁) * s1m -
      (3 / 2 : ℝ) * r_cap * Real.sqrt X_m * ((1 - 2 * p_m) - s0m + s1m)
  have hcpmid_m : (DInterval.sub
      (DInterval.add (DInterval.mul (DInterval.sub (DInterval.ofNat 1) (DInterval.mulNat 4 vmI))
          (DInterval.sub (DInterval.ofNat 1) (DInterval.mulNat 2 pmI)))
        (DInterval.add (DInterval.mul (DInterval.add (DInterval.mulNat 3 (DInterval.sub qmI pmI)) u0I) s0mI)
          (DInterval.mul (DInterval.sub (DInterval.mulNat 3 (DInterval.sub qmI pmI)) u1I) s1mI)))
      (DInterval.mul (DInterval.divNat (DInterval.mulNat 3 (DInterval.mul rcapI sqXm)) 2)
        (DInterval.add (DInterval.sub (DInterval.sub (DInterval.ofNat 1) (DInterval.mulNat 2 pmI)) s0mI) s1mI))).mem
      c_p_mid := by
    have hm := DInterval.mem_sub
      (DInterval.mem_add hdv_m
        (DInterval.mem_add (DInterval.mem_mul (DInterval.mem_add h3qp_m hu0_m) hs0m_m)
          (DInterval.mem_mul (DInterval.mem_sub h3qp_m hu1_m) hs1m_m)))
      (DInterval.mem_mul h3h_m (DInterval.mem_add (DInterval.mem_sub hone2pm_m hs0m_m) hs1m_m))
    exact ⟨hm.1.trans_eq (by dsimp [c_p_mid]; ring), (by dsimp [c_p_mid]; ring : c_p_mid = _).trans_le hm.2⟩
  have hds0_m : (DInterval.divNat (DInterval.sub s0uI s0lI) 2).mem ((s0u - s0l) / 2) :=
    DInterval.mem_divNat (DInterval.mem_sub hs0u_m hs0l_m) (by decide)
  have hds1_m : (DInterval.divNat (DInterval.sub s1uI s1lI) 2).mem ((s1u - s1l) / 2) :=
    DInterval.mem_divNat (DInterval.mem_sub hs1u_m hs1l_m) (by decide)
  set p_err := |c_p_mid| * ep +
      ep * (|3 * (q_m - p_m) + u₀ + (3 / 2 : ℝ) * r_cap * Real.sqrt X_m| * ((s0u - s0l) / 2) +
        |3 * (q_m - p_m) - u₁ - (3 / 2 : ℝ) * r_cap * Real.sqrt X_m| * ((s1u - s1l) / 2)) +
      (3 + 3 * (s0u + s1u)) * ep ^ 2
  set pErrI := DInterval.add
      (DInterval.add
        (DInterval.mul (diAbs5To9 (DInterval.sub
          (DInterval.add (DInterval.mul (DInterval.sub (DInterval.ofNat 1) (DInterval.mulNat 4 vmI))
              (DInterval.sub (DInterval.ofNat 1) (DInterval.mulNat 2 pmI)))
            (DInterval.add (DInterval.mul (DInterval.add (DInterval.mulNat 3 (DInterval.sub qmI pmI)) u0I) s0mI)
              (DInterval.mul (DInterval.sub (DInterval.mulNat 3 (DInterval.sub qmI pmI)) u1I) s1mI)))
          (DInterval.mul (DInterval.divNat (DInterval.mulNat 3 (DInterval.mul rcapI sqXm)) 2)
            (DInterval.add (DInterval.sub (DInterval.sub (DInterval.ofNat 1) (DInterval.mulNat 2 pmI)) s0mI) s1mI)))) epI)
        (DInterval.mul epI
          (DInterval.add
            (DInterval.mul (diAbs5To9 (DInterval.add (DInterval.add (DInterval.mulNat 3 (DInterval.sub qmI pmI)) u0I)
              (DInterval.divNat (DInterval.mulNat 3 (DInterval.mul rcapI sqXm)) 2)))
              (DInterval.divNat (DInterval.sub s0uI s0lI) 2))
            (DInterval.mul (diAbs5To9 (DInterval.sub (DInterval.sub (DInterval.mulNat 3 (DInterval.sub qmI pmI)) u1I)
              (DInterval.divNat (DInterval.mulNat 3 (DInterval.mul rcapI sqXm)) 2)))
              (DInterval.divNat (DInterval.sub s1uI s1lI) 2)))))
      (DInterval.mul (DInterval.add (DInterval.ofNat 3) (DInterval.mulNat 3 (DInterval.add s0uI s1uI)))
        (DInterval.sq epI))
  have hpErr_m : pErrI.mem p_err :=
    DInterval.mem_add
      (DInterval.mem_add (DInterval.mem_mul (mem_diAbs5To9 hcpmid_m) hep_m)
        (DInterval.mem_mul hep_m
          (DInterval.mem_add
            (DInterval.mem_mul (mem_diAbs5To9 (DInterval.mem_add (DInterval.mem_add h3qp_m hu0_m) h3h_m)) hds0_m)
            (DInterval.mem_mul (mem_diAbs5To9 (DInterval.mem_sub (DInterval.mem_sub h3qp_m hu1_m) h3h_m)) hds1_m))))
      (DInterval.mem_mul
        (DInterval.mem_add h3 (by simpa using DInterval.mem_mulNat 3 (DInterval.mem_add hs0u_m hs1u_m)))
        (DInterval.mem_sq hep_m))
  have h3sq_m : (DInterval.divNat (DInterval.mulNat 3 sqXm) 2).mem ((3 / 2 : ℝ) * Real.sqrt X_m) := by
    have hm := DInterval.mem_divNat (by simpa using DInterval.mem_mulNat 3 hsqXm_m) (by decide : 0 < 2)
    simpa [show (3 * Real.sqrt X_m) / (2 : ℝ) = (3 / 2 : ℝ) * Real.sqrt X_m by ring] using hm
  have hrcapM_m : (DInterval.mul rcapI
      (DInterval.add
        (DInterval.sub (DInterval.mul xM sqXm)
          (DInterval.mul (DInterval.divNat (DInterval.mulNat 3 sqXm) 2)
            (DInterval.add (DInterval.mul qmI s0mI) (DInterval.mul pmI s1mI))))
        (DInterval.divPos (DInterval.mulNat 3 (DInterval.sq (ptDI dXM_s)))
          (DInterval.mulNat 8 sqXlo)))).mem
      (r_cap * (X_m ^ (3 / 2 : ℝ) - (3 / 2 : ℝ) * Real.sqrt X_m * (q_m * s0m + p_m * s1m) +
        (3 * dXM_s.toReal ^ 2) / (8 * Real.sqrt X_lo))) :=
    DInterval.mem_mul hrcap_m
      (DInterval.mem_add
        (DInterval.mem_sub hxm32_m (DInterval.mem_mul h3sq_m
          (DInterval.mem_add (DInterval.mem_mul hqm_m hs0m_m) (DInterval.mem_mul hpm_m hs1m_m))))
        hremM_m)
  have hrcap_le_hi :
      r_cap * (X_m ^ (3 / 2 : ℝ) - (3 / 2 : ℝ) * Real.sqrt X_m * (q_m * s0m + p_m * s1m) +
        (3 / (8 * Real.sqrt X_lo)) * dX_max ^ 2) ≤
      r_cap * (X_m ^ (3 / 2 : ℝ) - (3 / 2 : ℝ) * Real.sqrt X_m * (q_m * s0m + p_m * s1m) +
        (3 * dXM_s.toReal ^ 2) / (8 * Real.sqrt X_lo)) :=
    mul_le_mul_of_nonneg_left (by linarith [hrem_le]) hrcap
  have hcConst_le :
      (DInterval.sub
        (DInterval.sub (DInterval.mul vmI (DInterval.sub (DInterval.ofNat 1) (DInterval.mulNat 2 vmI)))
          (DInterval.mul rcapI
            (DInterval.add
              (DInterval.sub (DInterval.mul xM sqXm)
                (DInterval.mul (DInterval.divNat (DInterval.mulNat 3 sqXm) 2)
                  (DInterval.add (DInterval.mul qmI s0mI) (DInterval.mul pmI s1mI))))
              (DInterval.divPos (DInterval.mulNat 3 (DInterval.sq (ptDI dXM_s)))
                (DInterval.mulNat 8 sqXlo)))))
        pErrI).lo.toReal ≤
      v_m * (1 - 2 * v_m) -
        r_cap * (X_m ^ (3 / 2 : ℝ) - (3 / 2 : ℝ) * Real.sqrt X_m * (q_m * s0m + p_m * s1m) +
          (3 / (8 * Real.sqrt X_lo)) * dX_max ^ 2) - p_err := by
    have hm := (DInterval.mem_sub (DInterval.mem_sub hv1m2v_m hrcapM_m) hpErr_m).1
    linarith [hm, hrcap_le_hi]
  have hb0_m : (DInterval.sub (DInterval.mul qmI (DInterval.sub (DInterval.mulNat 3 pmI) u0I))
      (DInterval.mul (DInterval.divNat (DInterval.mulNat 3 (DInterval.mul rcapI sqXm)) 2) qmI)).mem
      (q_m * (3 * p_m - u₀) - (3 / 2 : ℝ) * r_cap * Real.sqrt X_m * q_m) :=
    DInterval.mem_sub
      (DInterval.mem_mul hqm_m (DInterval.mem_sub (by simpa using DInterval.mem_mulNat 3 hpm_m) hu0_m))
      (DInterval.mem_mul h3h_m hqm_m)
  have hb1_m : (DInterval.sub (DInterval.mul pmI (DInterval.sub (DInterval.mulNat 3 qmI) u1I))
      (DInterval.mul (DInterval.divNat (DInterval.mulNat 3 (DInterval.mul rcapI sqXm)) 2) pmI)).mem
      (p_m * (3 * q_m - u₁) - (3 / 2 : ℝ) * r_cap * Real.sqrt X_m * p_m) :=
    DInterval.mem_sub
      (DInterval.mem_mul hpm_m (DInterval.mem_sub (by simpa using DInterval.mem_mulNat 3 hqm_m) hu1_m))
      (DInterval.mem_mul h3h_m hpm_m)
  have hq0_s := (convexQuadMinLoDI_sound hq0_eq (DInterval.mem_divPos hu0_pg hql_m hu0_m)
    hb0_m hs0l_m hs0u_m).2
  have hq1_s := (convexQuadMinLoDI_sound hq1_eq (DInterval.mem_divPos hu1_pg hpl_m hu1_m)
    hb1_m hs1l_m hs1u_m).2
  dsimp only [v_m, X_m, X_lo, q_m, p_m, s0m, s1m] at hcConst_le hq0_s hq1_s
  rw [SInt.toReal_add, SInt.toReal_add]
  linarith only [hcConst_le, hq0_s, hq1_s, hmain]

theorem defectRectLbAndHpConstLo5To9DI_sound {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {plI puI vI qlI quI s0lI s0uI s1lI s1uI a0lI a0uI a1lI a1uI : DInterval}
    {scLb hpLb : SInt} {p_l p_u s0l s0u s1l s1u a0l a0u a1l a1u a₀ a₁ : ℝ}
    (h : defectRectLbAndHpConstLo5To9DI plI puI vI qlI quI s0lI s0uI s1lI s1uI
      a0lI a0uI a1lI a1uI = some (scLb, hpLb))
    (hpl0 : 0 ≤ p_l) (hpu1 : p_u ≤ 1)
    (hpl_m : plI.mem p_l) (hpu_m : puI.mem p_u)
    (hql_m : qlI.mem (1 - p_u)) (hqu_m : quI.mem (1 - p_l))
    (hv_lo_nn : 0 ≤ vI.lo.toReal) (hv_ord : vI.lo.toReal ≤ vI.hi.toReal)
    (hv_m : vI.mem ((P (Ioi (0 : ℝ)) : ℝ) * (1 - (P (Ioi (0 : ℝ)) : ℝ))))
    (hp : (P (Ioi (0 : ℝ)) : ℝ) ∈ Icc p_l p_u)
    (hs0l0 : 0 ≤ s0l) (hs0l_m : s0lI.mem s0l) (hs0u_m : s0uI.mem s0u)
    (hs₀ : (∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P) ∈ Icc s0l s0u)
    (hs1l0 : 0 ≤ s1l) (hs1l_m : s1lI.mem s1l) (hs1u_m : s1uI.mem s1u)
    (hs₁ : (∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P) ∈ Icc s1l s1u)
    (ha0l0 : 0 ≤ a0l) (ha0l_m : a0lI.mem a0l) (ha0u_m : a0uI.mem a0u) (ha₀ : a₀ ∈ Icc a0l a0u)
    (ha1l0 : 0 ≤ a1l) (ha1l_m : a1lI.mem a1l) (ha1u_m : a1uI.mem a1u) (ha₁ : a₁ ∈ Icc a1l a1u)
    (hb0 : ∀ᵐ u ∂Mixture.negativeSignNoise P, u ≤ a₀)
    (hb1 : ∀ᵐ u ∂Mixture.positiveSignNoise P, -a₁ ≤ u)
    (hsc_ineq :
      let p := (P (Ioi (0 : ℝ)) : ℝ)
      let q := 1 - p
      let s0v := ∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P
      let s1v := ∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P
      bernoulliDefectSq sigmaLo5To9Real p + 6 * (p * q) * inwardConcaveF a₀ a₁ +
        q * ((3 * p * (sigmaLo5To9Real + 3) - (sigmaLo5To9Real + 7) * a₀) * s0v +
          (sigmaLo5To9Real + 1) * s0v ^ 2 / a₀) +
        p * ((3 * q * (sigmaLo5To9Real + 1) - (sigmaLo5To9Real + 5) * a₁) * s1v +
          (sigmaLo5To9Real - 1) * s1v ^ 2 / a₁) ≤
          supportGapDefect P * (signScaleH P) ^ 3) :
    let p := (P (Ioi (0 : ℝ)) : ℝ)
    let q := 1 - p
    let s0v := ∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P
    let s1v := ∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P
    scLb.toReal ≤ supportGapDefect P * (signScaleH P) ^ 3 ∧
      hpLb.toReal ≤ bernoulliDefectSq sigmaLo5To9Real p + 6 * (p * q) * inwardConcaveF a₀ a₁ +
        q * s0v * (3 * p * (sigmaLo5To9Real + 3) - 6 * a₀) +
        p * s1v * (3 * q * (sigmaLo5To9Real + 1) - 6 * a₁) := by
  unfold defectRectLbAndHpConstLo5To9DI at h
  obtain ⟨hg, h⟩ := guard_cond_eq_some h
  obtain ⟨in0, hin0_eq, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨in1, hin1_eq, h⟩ := Option.bind_eq_some_iff.mp h
  simp only [forceHighSInt_eq, Option.some.injEq, Prod.mk.injEq] at h
  rcases h with ⟨hsc_eq, hhp_eq⟩
  subst hsc_eq; subst hhp_eq
  simp only [Bool.and_eq_true] at hg
  rcases hg with ⟨ha0u_pg, ha1u_pg⟩
  have ha0u_pos : 0 < a0u := ((DInterval.posGuard_iff a0uI).mp ha0u_pg).trans_le ha0u_m.1
  have ha1u_pos : 0 < a1u := ((DInterval.posGuard_iff a1uI).mp ha1u_pg).trans_le ha1u_m.1
  obtain ⟨hσ3, hσ10⟩ := sigmaLo5To9Real_bounds
  have hmain := defect_rect_lb_and_hp_const_le hP hσ3 hσ10 hpl0 hpu1 hp
    ⟨hv_m.1, hv_m.2⟩ hs0l0 hs₀ hs1l0 hs₁ ha0l0 ha0u_pos ha₀ ha1l0 ha1u_pos ha₁ hb0 hb1 hsc_ineq
  dsimp only at hmain ⊢
  have hbSig := bernoulliDefectSqLb5To9DI_sound hpl_m hpu_m
  have hfLo := inwardConcaveMinLo5To9DI_sound ha0l_m ha0u_m ha1l_m ha1u_m
  have htF :
      (DInterval.mulNat 6 (ptDI (mulNonnegIccLoDI vI.lo vI.hi
        (inwardConcaveMinLo5To9DI a0lI a0uI a1lI a1uI)))).lo.toReal ≤
      6 * (if 0 ≤ min (min (inwardConcaveF a0l a1l) (inwardConcaveF a0l a1u))
        (min (inwardConcaveF a0u a1l) (inwardConcaveF a0u a1u))
        then vI.lo.toReal else vI.hi.toReal) *
        min (min (inwardConcaveF a0l a1l) (inwardConcaveF a0l a1u))
          (min (inwardConcaveF a0u a1l) (inwardConcaveF a0u a1u)) := by
    have hm1 := (DInterval.mem_mulNat 6
      (ptDI_mem_self (mulNonnegIccLoDI vI.lo vI.hi (inwardConcaveMinLo5To9DI a0lI a0uI a1lI a1uI)))).1
    have hm2 := mulNonnegIccLoDI_le_ite hv_lo_nn hv_ord le_rfl le_rfl hfLo
    simpa [mul_assoc] using hm1.trans (mul_le_mul_of_nonneg_left hm2 (by positivity : (0 : ℝ) ≤ (6 : ℕ)))
  have hsig := sigmaLo5To9I_mem
  have h1 : (DInterval.ofNat 1).mem (1 : ℝ) := by simpa using DInterval.mem_ofNat 1
  have h3 : (DInterval.ofNat 3).mem (3 : ℝ) := by simpa using DInterval.mem_ofNat 3
  have h5 : (DInterval.ofNat 5).mem (5 : ℝ) := by simpa using DInterval.mem_ofNat 5
  have h7 : (DInterval.ofNat 7).mem (7 : ℝ) := by simpa using DInterval.mem_ofNat 7
  have hc0_m : (DInterval.sub (DInterval.mul (DInterval.mulNat 3 plI) (DInterval.add sigmaLo5To9I (DInterval.ofNat 3)))
      (DInterval.mul (DInterval.add sigmaLo5To9I (DInterval.ofNat 7)) a0uI)).mem
      (3 * p_l * (sigmaLo5To9Real + 3) - (sigmaLo5To9Real + 7) * a0u) :=
    DInterval.mem_sub
      (DInterval.mem_mul (by simpa using DInterval.mem_mulNat 3 hpl_m) (DInterval.mem_add hsig h3))
      (DInterval.mem_mul (DInterval.mem_add hsig h7) ha0u_m)
  have hc1_m : (DInterval.sub (DInterval.mul (DInterval.mulNat 3 qlI) (DInterval.add sigmaLo5To9I (DInterval.ofNat 1)))
      (DInterval.mul (DInterval.add sigmaLo5To9I (DInterval.ofNat 5)) a1uI)).mem
      (3 * (1 - p_u) * (sigmaLo5To9Real + 1) - (sigmaLo5To9Real + 5) * a1u) :=
    DInterval.mem_sub
      (DInterval.mem_mul (by simpa using DInterval.mem_mulNat 3 hql_m) (DInterval.mem_add hsig h1))
      (DInterval.mem_mul (DInterval.mem_add hsig h5) ha1u_m)
  have hin0_s := (convexQuadMinLoDI_sound hin0_eq
    (DInterval.mem_divPos ha0u_pg (DInterval.mem_add hsig h1) ha0u_m) hc0_m hs0l_m hs0u_m).2
  have hin1_s := (convexQuadMinLoDI_sound hin1_eq
    (DInterval.mem_divPos ha1u_pg (DInterval.mem_sub hsig h1) ha1u_m) hc1_m hs1l_m hs1u_m).2
  have hql0 : 0 ≤ 1 - p_u := by linarith
  have hq_ord : 1 - p_u ≤ 1 - p_l := by linarith [hp.1.trans hp.2]
  have hp_ord : p_l ≤ p_u := hp.1.trans hp.2
  have ht0 := mulNonnegIccLoDI_le_ite hql0 hq_ord hql_m.1 hqu_m.2 hin0_s
  have ht1 := mulNonnegIccLoDI_le_ite hpl0 hp_ord hpl_m.1 hpu_m.2 hin1_s
  have hhp0c : (DInterval.sub (DInterval.mul (DInterval.mulNat 3 plI) (DInterval.add sigmaLo5To9I (DInterval.ofNat 3)))
      (DInterval.mulNat 6 a0uI)).lo.toReal ≤ 3 * p_l * (sigmaLo5To9Real + 3) - 6 * a0u :=
    (DInterval.mem_sub
      (DInterval.mem_mul (by simpa using DInterval.mem_mulNat 3 hpl_m) (DInterval.mem_add hsig h3))
      (by simpa using DInterval.mem_mulNat 6 ha0u_m)).1
  have hhp1c : (DInterval.sub (DInterval.mul (DInterval.mulNat 3 qlI) (DInterval.add sigmaLo5To9I (DInterval.ofNat 1)))
      (DInterval.mulNat 6 a1uI)).lo.toReal ≤ 3 * (1 - p_u) * (sigmaLo5To9Real + 1) - 6 * a1u :=
    (DInterval.mem_sub
      (DInterval.mem_mul (by simpa using DInterval.mem_mulNat 3 hql_m) (DInterval.mem_add hsig h1))
      (by simpa using DInterval.mem_mulNat 6 ha1u_m)).1
  have hqs0_ord : (1 - p_u) * s0l ≤ (1 - p_l) * s0u :=
    mul_le_mul hq_ord (hs₀.1.trans hs₀.2) hs0l0 (by linarith)
  have hps1_ord : p_l * s1l ≤ p_u * s1u :=
    mul_le_mul hp_ord (hs₁.1.trans hs₁.2) hs1l0 (hpl0.trans hp_ord)
  have hhp0 := mulNonnegIccLoDI_le_ite (mul_nonneg hql0 hs0l0) hqs0_ord
    (DInterval.mem_mul hql_m hs0l_m).1 (DInterval.mem_mul hqu_m hs0u_m).2 hhp0c
  have hhp1 := mulNonnegIccLoDI_le_ite (mul_nonneg hpl0 hs1l0) hps1_ord
    (DInterval.mem_mul hpl_m hs1l_m).1 (DInterval.mem_mul hpu_m hs1u_m).2 hhp1c
  simp only [SInt.toReal_add]
  exact ⟨by linarith [hbSig, htF, ht0, ht1, hmain.1],
    by linarith [hbSig, htF, hhp0, hhp1, hmain.2]⟩

theorem coupledDefectExcessLo5To9DI_sound {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {plI puI vI qlI quI s0lI s0uI s1lI s1uI a0lI a0uI a1lI a1uI dcapI : DInterval}
    {out : SInt} {p_l p_u s0l s0u s1l s1u a0l a0u a1l a1u a₀ a₁ D_cap : ℝ}
    (h : coupledDefectExcessLo5To9DI plI puI vI qlI quI s0lI s0uI s1lI s1uI
      a0lI a0uI a1lI a1uI dcapI = some out)
    (hpl0 : 0 ≤ p_l) (hpu1 : p_u ≤ 1)
    (hpl_pos : 0 < p_l) (hql_pos : 0 < 1 - p_u)
    (hpl_m : plI.mem p_l) (hpu_m : puI.mem p_u)
    (hql_m : qlI.mem (1 - p_u)) (hqu_m : quI.mem (1 - p_l))
    (hv_lo_nn : 0 ≤ vI.lo.toReal) (hv_ord : vI.lo.toReal ≤ vI.hi.toReal)
    (hv_m : vI.mem ((P (Ioi (0 : ℝ)) : ℝ) * (1 - (P (Ioi (0 : ℝ)) : ℝ))))
    (hp : (P (Ioi (0 : ℝ)) : ℝ) ∈ Icc p_l p_u)
    (hs0l0 : 0 ≤ s0l) (hs0l_m : s0lI.mem s0l) (hs0u_m : s0uI.mem s0u)
    (hs₀ : (∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P) ∈ Icc s0l s0u)
    (hs1l0 : 0 ≤ s1l) (hs1l_m : s1lI.mem s1l) (hs1u_m : s1uI.mem s1u)
    (hs₁ : (∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P) ∈ Icc s1l s1u)
    (ha0l0 : 0 ≤ a0l) (ha0l_m : a0lI.mem a0l) (ha0u_m : a0uI.mem a0u) (ha₀ : a₀ ∈ Icc a0l a0u)
    (ha1l0 : 0 ≤ a1l) (ha1l_m : a1lI.mem a1l) (ha1u_m : a1uI.mem a1u) (ha₁ : a₁ ∈ Icc a1l a1u)
    (hb0 : ∀ᵐ u ∂Mixture.negativeSignNoise P, u ≤ a₀)
    (hb1 : ∀ᵐ u ∂Mixture.positiveSignNoise P, -a₁ ≤ u)
    (hdcap_m : dcapI.mem D_cap)
    (hsc_ineq :
      let p := (P (Ioi (0 : ℝ)) : ℝ)
      let q := 1 - p
      let s0v := ∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P
      let s1v := ∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P
      bernoulliDefectSq sigmaLo5To9Real p + 6 * (p * q) * inwardConcaveF a₀ a₁ +
        q * ((3 * p * (sigmaLo5To9Real + 3) - (sigmaLo5To9Real + 7) * a₀) * s0v +
          (sigmaLo5To9Real + 1) * s0v ^ 2 / a₀) +
        p * ((3 * q * (sigmaLo5To9Real + 1) - (sigmaLo5To9Real + 5) * a₁) * s1v +
          (sigmaLo5To9Real - 1) * s1v ^ 2 / a₁) ≤
          supportGapDefect P * (signScaleH P) ^ 3) :
    out.toReal ≤ (supportGapDefect P - D_cap) * (signScaleH P) ^ 3 := by
  unfold coupledDefectExcessLo5To9DI at h
  obtain ⟨hg1, h⟩ := guard_cond_eq_some h
  obtain ⟨hg2, h⟩ := guard_cond_eq_some h
  obtain ⟨sqXm, hsqXm_eq, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨sqXlo, hsqXlo_eq, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨h8_pg, h⟩ := guard_cond_eq_some h
  obtain ⟨q0, hq0_eq, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨q1, hq1_eq, h⟩ := Option.bind_eq_some_iff.mp h
  simp only [forceHighSInt_eq, Option.some.injEq] at h
  subst h
  simp only [Bool.and_eq_true] at hg1 hg2
  rcases hg1 with ⟨⟨ha0u_pg, ha1u_pg⟩, hdcap_ng⟩
  rcases hg2 with ⟨hxLo_pg, hxM_ng⟩
  have ha0u_pos : 0 < a0u := ((DInterval.posGuard_iff a0uI).mp ha0u_pg).trans_le ha0u_m.1
  have ha1u_pos : 0 < a1u := ((DInterval.posGuard_iff a1uI).mp ha1u_pg).trans_le ha1u_m.1
  have hDcap : 0 ≤ D_cap := ((DInterval.nonnegGuard_iff dcapI).mp hdcap_ng).trans hdcap_m.1
  set X_lo : ℝ := vI.lo.toReal + (1 - p_u) * s0l + p_l * s1l
  set X_hi : ℝ := vI.hi.toReal + (1 - p_l) * s0u + p_u * s1u
  set X_m : ℝ := (X_lo + X_hi) / 2
  have hxLo_m : (DInterval.add (DInterval.add (ptDI vI.lo) (DInterval.mul qlI s0lI))
      (DInterval.mul plI s1lI)).mem X_lo :=
    DInterval.mem_add (DInterval.mem_add (ptDI_mem_self vI.lo) (DInterval.mem_mul hql_m hs0l_m))
      (DInterval.mem_mul hpl_m hs1l_m)
  have hxHi_m : (DInterval.add (DInterval.add (ptDI vI.hi) (DInterval.mul quI s0uI))
      (DInterval.mul puI s1uI)).mem X_hi :=
    DInterval.mem_add (DInterval.mem_add (ptDI_mem_self vI.hi) (DInterval.mem_mul hqu_m hs0u_m))
      (DInterval.mem_mul hpu_m hs1u_m)
  have hxM_m : (DInterval.divNat (DInterval.add
      (DInterval.add (DInterval.add (ptDI vI.lo) (DInterval.mul qlI s0lI)) (DInterval.mul plI s1lI))
      (DInterval.add (DInterval.add (ptDI vI.hi) (DInterval.mul quI s0uI)) (DInterval.mul puI s1uI))) 2).mem X_m :=
    DInterval.mem_divNat (DInterval.mem_add hxLo_m hxHi_m) (by decide)
  have hX_pos : 0 < X_lo := ((DInterval.posGuard_iff _).mp hxLo_pg).trans_le hxLo_m.1
  have hXm_nn : 0 ≤ X_m := ((DInterval.nonnegGuard_iff _).mp hxM_ng).trans hxM_m.1
  have hsqXm_m := mem_sqrtCheckedFast5To9 hsqXm_eq hxM_m
  have hsqXlo_m := mem_sqrtCheckedFast5To9 hsqXlo_eq hxLo_m
  obtain ⟨hσ3, hσ10⟩ := sigmaLo5To9Real_bounds
  have hmain := coupled_defect_excess_le hP hσ3 hσ10 hpl0 hpu1 hp
    ⟨hv_m.1, hv_m.2⟩ hs0l0 hs₀ hs1l0 hs₁ ha0l0 ha0u_pos ha₀ ha1l0 ha1u_pos ha₁
    hb0 hb1 hDcap hX_pos hsc_ineq hql_pos hpl_pos
  have hhalfW_m := DInterval.mem_divNat (DInterval.mem_sub hxHi_m hxLo_m) (by decide : 0 < 2)
  have hrem_m : (DInterval.divPos (DInterval.mulNat 3 (DInterval.sq
      (DInterval.divNat (DInterval.sub
        (DInterval.add (DInterval.add (ptDI vI.hi) (DInterval.mul quI s0uI)) (DInterval.mul puI s1uI))
        (DInterval.add (DInterval.add (ptDI vI.lo) (DInterval.mul qlI s0lI)) (DInterval.mul plI s1lI))) 2)))
      (DInterval.mulNat 8 sqXlo)).mem ((3 / (8 * Real.sqrt X_lo)) * ((X_hi - X_lo) / 2) ^ 2) := by
    have hm := DInterval.mem_divPos h8_pg
      (by simpa using DInterval.mem_mulNat 3 (DInterval.mem_sq hhalfW_m))
      (by simpa using DInterval.mem_mulNat 8 hsqXlo_m)
    simpa [show (3 * ((X_hi - X_lo) / 2) ^ 2) / (8 * Real.sqrt X_lo) =
      (3 / (8 * Real.sqrt X_lo)) * ((X_hi - X_lo) / 2) ^ 2 by ring] using hm
  have hxm32_m : (DInterval.mul
      (DInterval.divNat (DInterval.add
        (DInterval.add (DInterval.add (ptDI vI.lo) (DInterval.mul qlI s0lI)) (DInterval.mul plI s1lI))
        (DInterval.add (DInterval.add (ptDI vI.hi) (DInterval.mul quI s0uI)) (DInterval.mul puI s1uI))) 2) sqXm).mem
      (X_m ^ (3 / 2 : ℝ)) := by
    have hrp : X_m ^ (3 / 2 : ℝ) = X_m * Real.sqrt X_m := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add' hXm_nn (by norm_num),
        Real.rpow_one, Real.sqrt_eq_rpow]
    rw [hrp]; exact DInterval.mem_mul hxM_m hsqXm_m
  have hrhs0_hi :
      D_cap * (X_m ^ (3 / 2 : ℝ) + (3 / 2 : ℝ) * Real.sqrt X_m * (vI.hi.toReal - X_m) +
        (3 / (8 * Real.sqrt X_lo)) * ((X_hi - X_lo) / 2) ^ 2) ≤
      (DInterval.mul dcapI
        (DInterval.add
          (DInterval.add
            (DInterval.mul (DInterval.divNat (DInterval.add
              (DInterval.add (DInterval.add (ptDI vI.lo) (DInterval.mul qlI s0lI)) (DInterval.mul plI s1lI))
              (DInterval.add (DInterval.add (ptDI vI.hi) (DInterval.mul quI s0uI)) (DInterval.mul puI s1uI))) 2) sqXm)
            (DInterval.divNat (DInterval.mulNat 3 (DInterval.mul sqXm
              (DInterval.sub (ptDI vI.hi) (DInterval.divNat (DInterval.add
                (DInterval.add (DInterval.add (ptDI vI.lo) (DInterval.mul qlI s0lI)) (DInterval.mul plI s1lI))
                (DInterval.add (DInterval.add (ptDI vI.hi) (DInterval.mul quI s0uI)) (DInterval.mul puI s1uI))) 2)))) 2))
          (DInterval.divPos (DInterval.mulNat 3 (DInterval.sq
            (DInterval.divNat (DInterval.sub
              (DInterval.add (DInterval.add (ptDI vI.hi) (DInterval.mul quI s0uI)) (DInterval.mul puI s1uI))
              (DInterval.add (DInterval.add (ptDI vI.lo) (DInterval.mul qlI s0lI)) (DInterval.mul plI s1lI))) 2)))
            (DInterval.mulNat 8 sqXlo)))).hi.toReal := by
    have hmid_t := DInterval.mem_divNat
      (by simpa using DInterval.mem_mulNat 3 (DInterval.mem_mul hsqXm_m
        (DInterval.mem_sub (ptDI_mem_self vI.hi) hxM_m))) (by decide : 0 < 2)
    have hmid_t' : (DInterval.divNat (DInterval.mulNat 3 (DInterval.mul sqXm
        (DInterval.sub (ptDI vI.hi) (DInterval.divNat (DInterval.add
          (DInterval.add (DInterval.add (ptDI vI.lo) (DInterval.mul qlI s0lI)) (DInterval.mul plI s1lI))
          (DInterval.add (DInterval.add (ptDI vI.hi) (DInterval.mul quI s0uI)) (DInterval.mul puI s1uI))) 2)))) 2).mem
        ((3 / 2 : ℝ) * Real.sqrt X_m * (vI.hi.toReal - X_m)) := by
      simpa [show (3 * (Real.sqrt X_m * (vI.hi.toReal - X_m))) / (2 : ℝ) =
        (3 / 2 : ℝ) * Real.sqrt X_m * (vI.hi.toReal - X_m) by ring] using hmid_t
    exact (DInterval.mem_mul hdcap_m (DInterval.mem_add (DInterval.mem_add hxm32_m hmid_t') hrem_m)).2
  have hbSig := bernoulliDefectSqLb5To9DI_sound hpl_m hpu_m
  have hfLo := inwardConcaveMinLo5To9DI_sound ha0l_m ha0u_m ha1l_m ha1u_m
  have htF :
      (DInterval.mulNat 6 (ptDI (mulNonnegIccLoDI vI.lo vI.hi
        (inwardConcaveMinLo5To9DI a0lI a0uI a1lI a1uI)))).lo.toReal ≤
      6 * (if 0 ≤ min (min (inwardConcaveF a0l a1l) (inwardConcaveF a0l a1u))
        (min (inwardConcaveF a0u a1l) (inwardConcaveF a0u a1u))
        then vI.lo.toReal else vI.hi.toReal) *
        min (min (inwardConcaveF a0l a1l) (inwardConcaveF a0l a1u))
          (min (inwardConcaveF a0u a1l) (inwardConcaveF a0u a1u)) := by
    have hm1 := (DInterval.mem_mulNat 6
      (ptDI_mem_self (mulNonnegIccLoDI vI.lo vI.hi (inwardConcaveMinLo5To9DI a0lI a0uI a1lI a1uI)))).1
    have hm2 := mulNonnegIccLoDI_le_ite hv_lo_nn hv_ord le_rfl le_rfl hfLo
    simpa [mul_assoc] using hm1.trans (mul_le_mul_of_nonneg_left hm2 (by positivity : (0 : ℝ) ≤ (6 : ℕ)))
  have hsig := sigmaLo5To9I_mem
  have h1 : (DInterval.ofNat 1).mem (1 : ℝ) := by simpa using DInterval.mem_ofNat 1
  have h3 : (DInterval.ofNat 3).mem (3 : ℝ) := by simpa using DInterval.mem_ofNat 3
  have h5 : (DInterval.ofNat 5).mem (5 : ℝ) := by simpa using DInterval.mem_ofNat 5
  have h7 : (DInterval.ofNat 7).mem (7 : ℝ) := by simpa using DInterval.mem_ofNat 7
  have h3hd_m : (DInterval.divNat (DInterval.mulNat 3 (DInterval.mul dcapI sqXm)) 2).mem
      ((3 / 2 : ℝ) * D_cap * Real.sqrt X_m) := by
    have hm := DInterval.mem_divNat
      (by simpa using DInterval.mem_mulNat 3 (DInterval.mem_mul hdcap_m hsqXm_m)) (by decide : 0 < 2)
    simpa [show (3 * (D_cap * Real.sqrt X_m)) / (2 : ℝ) = (3 / 2 : ℝ) * D_cap * Real.sqrt X_m by ring] using hm
  set c0_lo := 3 * p_l * (sigmaLo5To9Real + 3) - (sigmaLo5To9Real + 7) * a0u
  set c1_lo := 3 * (1 - p_u) * (sigmaLo5To9Real + 1) - (sigmaLo5To9Real + 5) * a1u
  have hc0_m : (DInterval.sub (DInterval.mul (DInterval.mulNat 3 plI) (DInterval.add sigmaLo5To9I (DInterval.ofNat 3)))
      (DInterval.mul (DInterval.add sigmaLo5To9I (DInterval.ofNat 7)) a0uI)).mem c0_lo :=
    DInterval.mem_sub
      (DInterval.mem_mul (by simpa using DInterval.mem_mulNat 3 hpl_m) (DInterval.mem_add hsig h3))
      (DInterval.mem_mul (DInterval.mem_add hsig h7) ha0u_m)
  have hc1_m : (DInterval.sub (DInterval.mul (DInterval.mulNat 3 qlI) (DInterval.add sigmaLo5To9I (DInterval.ofNat 1)))
      (DInterval.mul (DInterval.add sigmaLo5To9I (DInterval.ofNat 5)) a1uI)).mem c1_lo :=
    DInterval.mem_sub
      (DInterval.mem_mul (by simpa using DInterval.mem_mulNat 3 hql_m) (DInterval.mem_add hsig h1))
      (DInterval.mem_mul (DInterval.mem_add hsig h5) ha1u_m)
  have hq_ord : 1 - p_u ≤ 1 - p_l := by linarith [hp.1.trans hp.2]
  have hp_ord : p_l ≤ p_u := hp.1.trans hp.2
  have hqc0_m : (⟨mulNonnegIccLoDI qlI.lo quI.hi _, mulNonnegIccHiDI qlI.lo quI.hi _⟩ : DInterval).mem
      ((if 0 ≤ c0_lo then 1 - p_u else 1 - p_l) * c0_lo) :=
    ⟨mulNonnegIccLoDI_le_ite hql_pos.le hq_ord hql_m.1 hqu_m.2 hc0_m.1,
     le_mulNonnegIccHiDI_ite hql_pos.le hq_ord hql_m.1 hqu_m.2 hc0_m.2⟩
  have hpc1_m : (⟨mulNonnegIccLoDI plI.lo puI.hi _, mulNonnegIccHiDI plI.lo puI.hi _⟩ : DInterval).mem
      ((if 0 ≤ c1_lo then p_l else p_u) * c1_lo) :=
    ⟨mulNonnegIccLoDI_le_ite hpl0 hp_ord hpl_m.1 hpu_m.2 hc1_m.1,
     le_mulNonnegIccHiDI_ite hpl0 hp_ord hpl_m.1 hpu_m.2 hc1_m.2⟩
  have hq0_s := (convexQuadMinLoDI_sound hq0_eq
    (DInterval.mem_divPos ha0u_pg (DInterval.mem_mul hql_m (DInterval.mem_add hsig h1)) ha0u_m)
    (DInterval.mem_sub hqc0_m (DInterval.mem_mul h3hd_m hqu_m)) hs0l_m hs0u_m).2
  have hq1_s := (convexQuadMinLoDI_sound hq1_eq
    (DInterval.mem_divPos ha1u_pg (DInterval.mem_mul hpl_m (DInterval.mem_sub hsig h1)) ha1u_m)
    (DInterval.mem_sub hpc1_m (DInterval.mem_mul h3hd_m hpu_m)) hs1l_m hs1u_m).2
  dsimp only [X_m, X_lo, X_hi, c0_lo, c1_lo] at hrhs0_hi hq0_s hq1_s hmain
  simp only [SInt.toReal_add, SInt.toReal_sub]
  linarith [hbSig, htF, hrhs0_hi, hq0_s, hq1_s, hmain]

theorem evalRect2dDualHi5To9DI_sound {xI yI a1I b1I : DInterval} {rhs1Hi : SInt}
    {use2 : Bool} {a2I b2I : DInterval} {rhs2Hi : SInt}
    {cxI cyI : DInterval} {cabsHi : SInt} {sgnPos : Bool} {l1U l2U : URat} {out : SInt}
    {x y a₁ b₁ a₂ b₂ cx cy cabs : ℝ}
    (h : evalRect2dDualHi5To9DI xI yI a1I b1I rhs1Hi use2 a2I b2I rhs2Hi
      cxI cyI cabsHi sgnPos l1U l2U = some out)
    (hx : xI.mem x) (hy : yI.mem y)
    (ha1 : a1I.mem a₁) (hb1 : b1I.mem b₁) (hrhs1 : a₁ * x + b₁ * y ≤ rhs1Hi.toReal)
    (ha2 : use2 = true → a2I.mem a₂) (hb2 : use2 = true → b2I.mem b₂)
    (hrhs2 : use2 = true → a₂ * x + b₂ * y ≤ rhs2Hi.toReal)
    (hcx : cxI.mem cx) (hcy : cyI.mem cy)
    (_hcabs0 : 0 ≤ cabs) (hcabs : cabs ≤ cabsHi.toReal) :
    cx * x + cy * y + cabs * |x + (if sgnPos then (1 : ℝ) else -1) * y| ≤ out.toReal := by
  unfold evalRect2dDualHi5To9DI at h
  obtain ⟨hlv, h⟩ := guard_cond_eq_some h
  simp only [forceHighSInt_eq, Option.some.injEq] at h
  subst h
  simp only [Bool.and_eq_true] at hlv
  rcases hlv with ⟨hl1_v, hl2_v⟩
  have hl1_m := DInterval.mem_ofURat hl1_v
  have hl2_m := DInterval.mem_ofURat hl2_v
  set cabsM := (SInt.maxZero cabsHi).toReal
  have hcabsM0 : 0 ≤ cabsM := by dsimp [cabsM]; rw [SInt.toReal_maxZero]; positivity
  have hcabs_le : cabs ≤ cabsM := by
    dsimp [cabsM]; rw [SInt.toReal_maxZero]; exact hcabs.trans (le_max_right 0 _)
  set sgn : ℝ := if sgnPos then 1 else -1
  have hmono :
      cx * x + cy * y + cabs * |x + sgn * y| ≤
        cx * x + cy * y + cabsM * |x + sgn * y| := by
    have := mul_le_mul_of_nonneg_right hcabs_le (abs_nonneg (x + sgn * y))
    linarith
  refine hmono.trans ?_
  set a2e : ℝ := if use2 then a₂ else 0
  set b2e : ℝ := if use2 then b₂ else 0
  set r2e : ℝ := if use2 then rhs2Hi.toReal else 0
  set l2e : ℝ := if use2 then l2U.toReal else 0
  have h2_ineq : a2e * x + b2e * y ≤ r2e := by
    cases huse : use2
    · simp [a2e, b2e, r2e, huse]
    · simpa [a2e, b2e, r2e, huse] using hrhs2 huse
  have hl2e_nn : 0 ≤ l2e := by
    cases use2 <;> simp [l2e, URat.toReal_nonneg]
  have hcorner : ∀ (xs ys : SInt),
      cx * xs.toReal + cy * ys.toReal + cabsM * |xs.toReal + sgn * ys.toReal| -
        l1U.toReal * (a₁ * xs.toReal + b₁ * ys.toReal - rhs1Hi.toReal) -
        l2e * (a2e * xs.toReal + b2e * ys.toReal - r2e) ≤
      (evalRect2dDualCornerHiDI a1I b1I (ptDI rhs1Hi) use2 a2I b2I (ptDI rhs2Hi)
        cxI cyI (ptDI (SInt.maxZero cabsHi)) sgnPos
        (DInterval.ofURat l1U) (DInterval.ofURat l2U) (ptDI xs) (ptDI ys)).toReal := by
    intro xs ys
    unfold evalRect2dDualCornerHiDI
    have hxy_m : (if sgnPos then DInterval.add (ptDI xs) (ptDI ys)
        else DInterval.sub (ptDI xs) (ptDI ys)).mem (xs.toReal + sgn * ys.toReal) := by
      cases hs : sgnPos
      · simpa [sgn, hs, sub_eq_add_neg] using DInterval.mem_sub (ptDI_mem_self xs) (ptDI_mem_self ys)
      · simpa [sgn, hs] using DInterval.mem_add (ptDI_mem_self xs) (ptDI_mem_self ys)
    have hobj := DInterval.mem_add
      (DInterval.mem_add (DInterval.mem_mul hcx (ptDI_mem_self xs))
        (DInterval.mem_mul hcy (ptDI_mem_self ys)))
      (DInterval.mem_mul (ptDI_mem_self (SInt.maxZero cabsHi)) (mem_diAbs5To9 hxy_m))
    have hp1 := DInterval.mem_mul hl1_m
      (DInterval.mem_sub (DInterval.mem_add (DInterval.mem_mul ha1 (ptDI_mem_self xs))
        (DInterval.mem_mul hb1 (ptDI_mem_self ys))) (ptDI_mem_self rhs1Hi))
    have hv1 := DInterval.mem_sub hobj hp1
    cases huse : use2
    · simp only [a2e, b2e, r2e, l2e, huse, Bool.false_eq_true, ↓reduceIte, zero_mul, sub_zero]
      exact hv1.2
    · have hp2 := DInterval.mem_mul hl2_m
        (DInterval.mem_sub (DInterval.mem_add (DInterval.mem_mul (ha2 huse) (ptDI_mem_self xs))
          (DInterval.mem_mul (hb2 huse) (ptDI_mem_self ys))) (ptDI_mem_self rhs2Hi))
      simp only [a2e, b2e, r2e, l2e, huse, ↓reduceIte]
      exact (DInterval.mem_sub hv1 hp2).2
  refine rect2d_dual_le hx hy hrhs1 h2_ineq hcabsM0 l1U.toReal_nonneg hl2e_nn ?_ ?_ ?_ ?_
  · exact (hcorner xI.lo yI.lo).trans (by
      simp only [SInt.toReal_max]
      exact ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _))
  · exact (hcorner xI.lo yI.hi).trans (by
      simp only [SInt.toReal_max]
      exact ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _))
  · exact (hcorner xI.hi yI.lo).trans (by
      simp only [SInt.toReal_max]
      exact (le_max_right _ _).trans (le_max_left _ _))
  · exact (hcorner xI.hi yI.hi).trans (by
      simp only [SInt.toReal_max]; exact le_max_right _ _)

theorem checkRect2dFarkas5To9DI_sound {xI yI a1I b1I : DInterval} {rhs1Hi : SInt}
    {use2 : Bool} {a2I b2I : DInterval} {rhs2Hi : SInt} {l1U l2U : URat}
    {x y a₁ b₁ a₂ b₂ : ℝ}
    (h : checkRect2dFarkas5To9DI xI yI a1I b1I rhs1Hi use2 a2I b2I rhs2Hi l1U l2U = true)
    (hx : xI.mem x) (hy : yI.mem y)
    (ha1 : a1I.mem a₁) (hb1 : b1I.mem b₁) (hrhs1 : a₁ * x + b₁ * y ≤ rhs1Hi.toReal)
    (ha2 : use2 = true → a2I.mem a₂) (hb2 : use2 = true → b2I.mem b₂)
    (hrhs2 : use2 = true → a₂ * x + b₂ * y ≤ rhs2Hi.toReal) : False := by
  unfold checkRect2dFarkas5To9DI at h
  dsimp only at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨hl1_v, hl2_v⟩, ⟨⟨hc00, hc01⟩, hc10⟩, hc11⟩
  have hl1_m := DInterval.mem_ofURat hl1_v
  have hl2_m := DInterval.mem_ofURat hl2_v
  set a2e : ℝ := if use2 then a₂ else 0
  set b2e : ℝ := if use2 then b₂ else 0
  set r2e : ℝ := if use2 then rhs2Hi.toReal else 0
  set l2e : ℝ := if use2 then l2U.toReal else 0
  have h2_ineq : a2e * x + b2e * y ≤ r2e := by
    cases huse : use2
    · simp [a2e, b2e, r2e, huse]
    · simpa [a2e, b2e, r2e, huse] using hrhs2 huse
  have hl2e_nn : 0 ≤ l2e := by cases use2 <;> simp [l2e, URat.toReal_nonneg]
  have hcorner : ∀ (xs ys : SInt),
      checkRect2dFarkasCornerDI a1I b1I (ptDI rhs1Hi) use2 a2I b2I (ptDI rhs2Hi)
        (DInterval.ofURat l1U) (DInterval.ofURat l2U) (ptDI xs) (ptDI ys) = true →
      0 < l1U.toReal * (a₁ * xs.toReal + b₁ * ys.toReal - rhs1Hi.toReal) +
        l2e * (a2e * xs.toReal + b2e * ys.toReal - r2e) := by
    intro xs ys hck
    unfold checkRect2dFarkasCornerDI at hck
    dsimp only at hck
    have hlt := (SInt.blt_iff _ _).mp hck
    rw [SInt.toReal_zero] at hlt
    have ht1 := DInterval.mem_mul hl1_m
      (DInterval.mem_sub (DInterval.mem_add (DInterval.mem_mul ha1 (ptDI_mem_self xs))
        (DInterval.mem_mul hb1 (ptDI_mem_self ys))) (ptDI_mem_self rhs1Hi))
    cases huse : use2
    · simp only [huse, Bool.false_eq_true, ↓reduceIte] at hlt
      simpa [a2e, b2e, r2e, l2e, huse] using hlt.trans_le ht1.1
    · simp only [huse, ↓reduceIte] at hlt
      have ht2 := DInterval.mem_mul hl2_m
        (DInterval.mem_sub (DInterval.mem_add (DInterval.mem_mul (ha2 huse) (ptDI_mem_self xs))
          (DInterval.mem_mul (hb2 huse) (ptDI_mem_self ys))) (ptDI_mem_self rhs2Hi))
      simpa [a2e, b2e, r2e, l2e, huse] using hlt.trans_le (DInterval.mem_add ht1 ht2).1
  exact rect2d_farkas_false hx hy hrhs1 h2_ineq l1U.toReal_nonneg hl2e_nn
    (hcorner xI.lo yI.lo hc00) (hcorner xI.lo yI.hi hc01)
    (hcorner xI.hi yI.lo hc10) (hcorner xI.hi yI.hi hc11)

/-! ## 3. Soundness of Section 4 (`betaBounds`, `selectRAndIhigh`, `cellKFsF`, `rawCap`, `Rect2DTree`) -/

private theorem abs_le_max_abs_endpoints {l u x : ℝ} (hx : x ∈ Icc l u) :
    |x| ≤ max |l| |u| := by
  refine abs_le.mpr ⟨?_, ?_⟩
  · have : -|l| ≤ l := neg_abs_le l
    have : |l| ≤ max |l| |u| := le_max_left _ _
    linarith [hx.1]
  · have : u ≤ |u| := le_abs_self u
    have : |u| ≤ max |l| |u| := le_max_right _ _
    linarith [hx.2]

theorem betaBounds5To9DI_sound {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {plI puI vI qlI quI s0lI s0uI s1lI s1uI out : DInterval}
    {p_l p_u s0l s0u s1l s1u : ℝ}
    (h : betaBounds5To9DI plI puI vI qlI quI s0lI s0uI s1lI s1uI = some out)
    (hpl0 : 0 ≤ p_l) (hpu1 : p_u ≤ 1)
    (hpl_m : plI.mem p_l) (hpu_m : puI.mem p_u)
    (hql_m : qlI.mem (1 - p_u)) (hqu_m : quI.mem (1 - p_l))
    (hv_m : vI.mem ((P (Ioi (0 : ℝ)) : ℝ) * (1 - (P (Ioi (0 : ℝ)) : ℝ))))
    (hp : (P (Ioi (0 : ℝ)) : ℝ) ∈ Icc p_l p_u)
    (hs0l0 : 0 ≤ s0l) (hs0l_m : s0lI.mem s0l) (hs0u_m : s0uI.mem s0u)
    (hs₀ : (∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P) ∈ Icc s0l s0u)
    (hs1l0 : 0 ≤ s1l) (hs1l_m : s1lI.mem s1l) (hs1u_m : s1uI.mem s1u)
    (hs₁ : (∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P) ∈ Icc s1l s1u) :
    out.mem (signedSecondMoment P) := by
  unfold betaBounds5To9DI at h
  obtain ⟨hg, h⟩ := guard_cond_eq_some h
  simp only [forceHighDI_eq, Option.some.injEq] at h
  subst h
  simp only [Bool.and_eq_true] at hg
  rcases hg with ⟨hh2_pos_b, _⟩
  set p := (P (Ioi (0 : ℝ)) : ℝ)
  set q := 1 - p
  set v := p * q
  set s₀ := ∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P
  set s₁ := ∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P
  have hp0 : 0 ≤ p := hpl0.trans hp.1
  have hp1 : p ≤ 1 := hp.2.trans hpu1
  have hq0 : 0 ≤ q := by dsimp [q]; linarith
  have hs00 : 0 ≤ s₀ := hs0l0.trans hs₀.1
  have hs10 : 0 ≤ s₁ := hs1l0.trans hs₁.1
  have hq_mem : q ∈ Icc (1 - p_u) (1 - p_l) := ⟨by dsimp [q]; linarith [hp.2], by dsimp [q]; linarith [hp.1]⟩
  have hvp_m := vp1m2pBounds5To9DI_sound hpl0 hpu1 hpl_m hpu_m hp
  have hps1_lo : (DInterval.mul plI s1lI).lo.toReal ≤ p * s₁ :=
    (DInterval.mem_mul hpl_m hs1l_m).1.trans (mul_le_mul hp.1 hs₁.1 hs1l0 hp0)
  have hps1_hi : p * s₁ ≤ (DInterval.mul puI s1uI).hi.toReal :=
    (mul_le_mul hp.2 hs₁.2 hs10 (hp0.trans hp.2)).trans (DInterval.mem_mul hpu_m hs1u_m).2
  have hqs0_lo : (DInterval.mul qlI s0lI).lo.toReal ≤ q * s₀ :=
    (DInterval.mem_mul hql_m hs0l_m).1.trans (mul_le_mul hq_mem.1 hs₀.1 hs0l0 hq0)
  have hqs0_hi : q * s₀ ≤ (DInterval.mul quI s0uI).hi.toReal :=
    (mul_le_mul hq_mem.2 hs₀.2 hs00 (hq0.trans hq_mem.2)).trans (DInterval.mem_mul hqu_m hs0u_m).2
  obtain ⟨_, _, hhw_pair⟩ := hP.signMass_pos_and_add_one
  have hqc : (P (Ioi (0 : ℝ))ᶜ : ℝ) = q := by dsimp [q, p]; linarith
  have hh2_eq : v + (q * s₀ + p * s₁) = (signScaleH P) ^ 2 := by
    rw [signScaleH_sq_eq hP]
    unfold Mixture.signTotalVariance Mixture.signNoiseBudget
    rw [hqc]
  have hh2_m : (⟨(DInterval.add (DInterval.add (ptDI vI.lo) (DInterval.mul qlI s0lI)) (DInterval.mul plI s1lI)).lo,
      (DInterval.add (DInterval.add (ptDI vI.hi) (DInterval.mul quI s0uI)) (DInterval.mul puI s1uI)).hi⟩ : DInterval).mem
      ((signScaleH P) ^ 2) := by
    rw [← hh2_eq]
    refine ⟨?_, ?_⟩
    · dsimp only [DInterval.add, ptDI]; simp only [SInt.toReal_add]
      linarith [hv_m.1, hqs0_lo, hps1_lo]
    · dsimp only [DInterval.add, ptDI]; simp only [SInt.toReal_add]
      linarith [hv_m.2, hqs0_hi, hps1_hi]
  have hb_eq := (beta_and_halfAbsMean_signNoise_eq hP).2.1
  have hvs_eq : v + Mixture.signNoiseBudget P = (signScaleH P) ^ 2 := by
    rw [← hh2_eq]; unfold Mixture.signNoiseBudget; rw [hqc]
  rw [hvs_eq] at hb_eq
  have hnum_m : (⟨SInt.sub (SInt.add (vp1m2pBounds5To9DI plI puI).lo (DInterval.mul plI s1lI).lo)
      (DInterval.mul quI s0uI).hi,
      SInt.sub (SInt.add (vp1m2pBounds5To9DI plI puI).hi (DInterval.mul puI s1uI).hi)
      (DInterval.mul qlI s0lI).lo⟩ : DInterval).mem (v * (1 - 2 * p) + (p * s₁ - q * s₀)) := by
    refine ⟨?_, ?_⟩
    · rw [SInt.toReal_sub, SInt.toReal_add]
      have : v * (1 - 2 * p) = p * (1 - p) * (1 - 2 * p) := rfl
      linarith [hvp_m.1, hps1_lo, hqs0_hi]
    · rw [SInt.toReal_sub, SInt.toReal_add]
      have : v * (1 - 2 * p) = p * (1 - p) * (1 - 2 * p) := rfl
      linarith [hvp_m.2, hps1_hi, hqs0_lo]
  have hqI := mem_divIccPosDI
    (denI := ⟨(DInterval.add (DInterval.add (ptDI vI.lo) (DInterval.mul qlI s0lI)) (DInterval.mul plI s1lI)).lo,
      (DInterval.add (DInterval.add (ptDI vI.hi) (DInterval.mul quI s0uI)) (DInterval.mul puI s1uI)).hi⟩)
    hh2_pos_b hnum_m hh2_m
  rw [← hb_eq] at hqI
  have hb_unit := abs_le.mp hP.abs_signedSecondMoment_le_one
  have hone : (DInterval.ofNat 1).hi.toReal = 1 := by
    unfold DInterval.ofNat; rw [sint_false_toReal]; unfold prawitzGridScale; norm_num
  refine ⟨?_, ?_⟩
  · rw [SInt.toReal_max, SInt.toReal_negate, hone]; exact max_le hb_unit.1 hqI.1
  · rw [SInt.toReal_min, hone]; exact le_min hb_unit.2 hqI.2

/-- Step-table support radius hypothesis proved by `n5_optimizer_localization_of_ge_4097`
and `n6_to_9_optimizer_localization_of_ge_4097`. -/
def StepSupportAtN (P : ProbabilityMeasure ℝ) (n : Nat) : Prop :=
  if n = 5 then
    (thirdAbsoluteMoment P ≤ 11 / 10 → ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ 11 / 5) ∧
    (thirdAbsoluteMoment P ≤ 23 / 20 → ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ 47 / 20) ∧
    (thirdAbsoluteMoment P ≤ 237 / 200 → ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ 49 / 20) ∧
    (∀ᵐ x ∂(P : Measure ℝ), |x| ≤ 99 / 40)
  else
    (thirdAbsoluteMoment P ≤ 11 / 10 → ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ 23 / 10) ∧
    (thirdAbsoluteMoment P ≤ 23 / 20 → ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ 12 / 5) ∧
    (∀ᵐ x ∂(P : Measure ℝ), |x| ≤ 5 / 2)

private theorem row_support_of_stepSupportAtN {P : ProbabilityMeasure ℝ} {n : Nat}
    (hn5 : 5 ≤ n) (hn9 : n ≤ 9) (hsupp : StepSupportAtN P n)
    {row : HighStripRowSpec} (hmem : row ∈ fiveToNineHighTable n) :
    row.n = n ∧ row.R.valid = true ∧ (41 / 20 : ℝ) ≤ row.R.toReal ∧ row.R.toReal ≤ 5 / 2 ∧
      (thirdAbsoluteMoment P ≤ row.ru.toReal → ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ row.R.toReal) := by
  unfold StepSupportAtN at hsupp
  interval_cases n
  · simp only [↓reduceIte] at hsupp
    simp only [fiveToNineHighTable, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · exact ⟨rfl, by decide, by unfold highRow_n5_0 URat.toReal; norm_num,
        by unfold highRow_n5_0 URat.toReal; norm_num,
        fun hr => by simpa [highRow_n5_0, URat.toReal] using hsupp.1 (by simpa [highRow_n5_0, URat.toReal] using hr)⟩
    · exact ⟨rfl, by decide, by unfold highRow_n5_1 URat.toReal; norm_num,
        by unfold highRow_n5_1 URat.toReal; norm_num,
        fun hr => by simpa [highRow_n5_1, URat.toReal] using hsupp.2.1 (by simpa [highRow_n5_1, URat.toReal] using hr)⟩
    · exact ⟨rfl, by decide, by unfold highRow_n5_2 URat.toReal; norm_num,
        by unfold highRow_n5_2 URat.toReal; norm_num,
        fun hr => by simpa [highRow_n5_2, URat.toReal] using hsupp.2.2.1 (by simpa [highRow_n5_2, URat.toReal] using hr)⟩
    · exact ⟨rfl, by decide, by unfold highRow_n5_3 URat.toReal; norm_num,
        by unfold highRow_n5_3 URat.toReal; norm_num,
        fun _ => by simpa [highRow_n5_3, URat.toReal] using hsupp.2.2.2⟩
  · simp only [show (6 : Nat) ≠ 5 by decide, ↓reduceIte] at hsupp
    simp only [fiveToNineHighTable, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl
    · exact ⟨rfl, by decide, by unfold highRow_n6_0 URat.toReal; norm_num,
        by unfold highRow_n6_0 URat.toReal; norm_num,
        fun hr => hsupp.1 (by simpa [highRow_n6_0, URat.toReal] using hr)⟩
    · exact ⟨rfl, by decide, by unfold highRow_n6_1 URat.toReal; norm_num,
        by unfold highRow_n6_1 URat.toReal; norm_num,
        fun hr => hsupp.2.1 (by simpa [highRow_n6_1, URat.toReal] using hr)⟩
    · exact ⟨rfl, by decide, by unfold highRow_n6_2 URat.toReal; norm_num,
        by unfold highRow_n6_2 URat.toReal; norm_num, fun _ => hsupp.2.2⟩
  · simp only [show (7 : Nat) ≠ 5 by decide, ↓reduceIte] at hsupp
    simp only [fiveToNineHighTable, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl
    · exact ⟨rfl, by decide, by unfold highRow_n7_0 URat.toReal; norm_num,
        by unfold highRow_n7_0 URat.toReal; norm_num,
        fun hr => hsupp.1 (by simpa [highRow_n7_0, URat.toReal] using hr)⟩
    · exact ⟨rfl, by decide, by unfold highRow_n7_1 URat.toReal; norm_num,
        by unfold highRow_n7_1 URat.toReal; norm_num,
        fun hr => hsupp.2.1 (by simpa [highRow_n7_1, URat.toReal] using hr)⟩
    · exact ⟨rfl, by decide, by unfold highRow_n7_2 URat.toReal; norm_num,
        by unfold highRow_n7_2 URat.toReal; norm_num, fun _ => hsupp.2.2⟩
  · simp only [show (8 : Nat) ≠ 5 by decide, ↓reduceIte] at hsupp
    simp only [fiveToNineHighTable, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl
    · exact ⟨rfl, by decide, by unfold highRow_n8_0 URat.toReal; norm_num,
        by unfold highRow_n8_0 URat.toReal; norm_num,
        fun hr => hsupp.1 (by simpa [highRow_n8_0, URat.toReal] using hr)⟩
    · exact ⟨rfl, by decide, by unfold highRow_n8_1 URat.toReal; norm_num,
        by unfold highRow_n8_1 URat.toReal; norm_num,
        fun hr => hsupp.2.1 (by simpa [highRow_n8_1, URat.toReal] using hr)⟩
    · exact ⟨rfl, by decide, by unfold highRow_n8_2 URat.toReal; norm_num,
        by unfold highRow_n8_2 URat.toReal; norm_num, fun _ => hsupp.2.2⟩
  · simp only [show (9 : Nat) ≠ 5 by decide, ↓reduceIte] at hsupp
    simp only [fiveToNineHighTable, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl
    · exact ⟨rfl, by decide, by unfold highRow_n9_0 URat.toReal; norm_num,
        by unfold highRow_n9_0 URat.toReal; norm_num,
        fun hr => hsupp.1 (by simpa [highRow_n9_0, URat.toReal] using hr)⟩
    · exact ⟨rfl, by decide, by unfold highRow_n9_1 URat.toReal; norm_num,
        by unfold highRow_n9_1 URat.toReal; norm_num,
        fun hr => hsupp.2.1 (by simpa [highRow_n9_1, URat.toReal] using hr)⟩
    · exact ⟨rfl, by decide, by unfold highRow_n9_2 URat.toReal; norm_num,
        by unfold highRow_n9_2 URat.toReal; norm_num, fun _ => hsupp.2.2⟩

private theorem exists_active_row_fiveToNine {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : Nat} (hn5 : 5 ≤ n) (hn9 : n ≤ 9)
    (hρ_top : thirdAbsoluteMoment P ≤ if n = 5 then (6 / 5 : ℝ) else (237 / 200 : ℝ)) :
    ∃ row ∈ fiveToNineHighTable n,
      thirdAbsoluteMoment P ∈ Icc row.rl.toReal row.ru.toReal := by
  have h1 : 1 ≤ thirdAbsoluteMoment P := hP.one_le_thirdAbsoluteMoment
  interval_cases n
  · simp only [↓reduceIte] at hρ_top
    rcases le_total (thirdAbsoluteMoment P) (11 / 10) with ha | ha
    · exact ⟨highRow_n5_0, by simp [fiveToNineHighTable], by unfold highRow_n5_0 URat.toReal; norm_num; exact ⟨h1, ha⟩⟩
    · rcases le_total (thirdAbsoluteMoment P) (23 / 20) with hb | hb
      · exact ⟨highRow_n5_1, by simp [fiveToNineHighTable], by unfold highRow_n5_1 URat.toReal; norm_num; exact ⟨ha, hb⟩⟩
      · rcases le_total (thirdAbsoluteMoment P) (237 / 200) with hc | hc
        · exact ⟨highRow_n5_2, by simp [fiveToNineHighTable], by unfold highRow_n5_2 URat.toReal; norm_num; exact ⟨hb, hc⟩⟩
        · exact ⟨highRow_n5_3, by simp [fiveToNineHighTable], by unfold highRow_n5_3 URat.toReal; norm_num; exact ⟨hc, hρ_top⟩⟩
  · simp only [show (6 : Nat) ≠ 5 by decide, ↓reduceIte] at hρ_top
    rcases le_total (thirdAbsoluteMoment P) (11 / 10) with ha | ha
    · exact ⟨highRow_n6_0, by simp [fiveToNineHighTable], by unfold highRow_n6_0 URat.toReal; norm_num; exact ⟨h1, ha⟩⟩
    · rcases le_total (thirdAbsoluteMoment P) (23 / 20) with hb | hb
      · exact ⟨highRow_n6_1, by simp [fiveToNineHighTable], by unfold highRow_n6_1 URat.toReal; norm_num; exact ⟨ha, hb⟩⟩
      · exact ⟨highRow_n6_2, by simp [fiveToNineHighTable], by unfold highRow_n6_2 URat.toReal; norm_num; exact ⟨hb, hρ_top⟩⟩
  · simp only [show (7 : Nat) ≠ 5 by decide, ↓reduceIte] at hρ_top
    rcases le_total (thirdAbsoluteMoment P) (11 / 10) with ha | ha
    · exact ⟨highRow_n7_0, by simp [fiveToNineHighTable], by unfold highRow_n7_0 URat.toReal; norm_num; exact ⟨h1, ha⟩⟩
    · rcases le_total (thirdAbsoluteMoment P) (23 / 20) with hb | hb
      · exact ⟨highRow_n7_1, by simp [fiveToNineHighTable], by unfold highRow_n7_1 URat.toReal; norm_num; exact ⟨ha, hb⟩⟩
      · exact ⟨highRow_n7_2, by simp [fiveToNineHighTable], by unfold highRow_n7_2 URat.toReal; norm_num; exact ⟨hb, hρ_top⟩⟩
  · simp only [show (8 : Nat) ≠ 5 by decide, ↓reduceIte] at hρ_top
    rcases le_total (thirdAbsoluteMoment P) (11 / 10) with ha | ha
    · exact ⟨highRow_n8_0, by simp [fiveToNineHighTable], by unfold highRow_n8_0 URat.toReal; norm_num; exact ⟨h1, ha⟩⟩
    · rcases le_total (thirdAbsoluteMoment P) (23 / 20) with hb | hb
      · exact ⟨highRow_n8_1, by simp [fiveToNineHighTable], by unfold highRow_n8_1 URat.toReal; norm_num; exact ⟨ha, hb⟩⟩
      · exact ⟨highRow_n8_2, by simp [fiveToNineHighTable], by unfold highRow_n8_2 URat.toReal; norm_num; exact ⟨hb, hρ_top⟩⟩
  · simp only [show (9 : Nat) ≠ 5 by decide, ↓reduceIte] at hρ_top
    rcases le_total (thirdAbsoluteMoment P) (11 / 10) with ha | ha
    · exact ⟨highRow_n9_0, by simp [fiveToNineHighTable], by unfold highRow_n9_0 URat.toReal; norm_num; exact ⟨h1, ha⟩⟩
    · rcases le_total (thirdAbsoluteMoment P) (23 / 20) with hb | hb
      · exact ⟨highRow_n9_1, by simp [fiveToNineHighTable], by unfold highRow_n9_1 URat.toReal; norm_num; exact ⟨ha, hb⟩⟩
      · exact ⟨highRow_n9_2, by simp [fiveToNineHighTable], by unfold highRow_n9_2 URat.toReal; norm_num; exact ⟨hb, hρ_top⟩⟩

theorem selectRAndIhigh5To9DI_sound {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : Nat} (hn5 : 5 ≤ n) (hn9 : n ≤ 9)
    {rlLo ruCHi gHiAbs iHi : SInt} {rUrat : URat}
    (h : selectRAndIhigh5To9DI n rlLo ruCHi gHiAbs = some (rUrat, iHi))
    (hsupp : StepSupportAtN P n)
    (hρ_top : thirdAbsoluteMoment P ≤ if n = 5 then (6 / 5 : ℝ) else (237 / 200 : ℝ))
    (hrl : rlLo.toReal ≤ thirdAbsoluteMoment P)
    (hru : thirdAbsoluteMoment P ≤ ruCHi.toReal)
    (hg : |thirdSignedMoment P| ≤ gHiAbs.toReal) :
    rUrat.valid = true ∧ (41 / 20 : ℝ) ≤ rUrat.toReal ∧ rUrat.toReal ≤ 5 / 2 ∧
      (∀ᵐ x ∂(P : Measure ℝ), |x| ≤ rUrat.toReal) ∧
      fourierHighIntegral P n ≤ iHi.toReal := by
  unfold selectRAndIhigh5To9DI at h
  obtain ⟨iHi0, hmax_eq, h⟩ := Option.bind_eq_some_iff.mp h
  simp only [forceHighSInt_eq, Option.some.injEq, Prod.mk.injEq] at h
  rcases h with ⟨hr_eq, hi_eq⟩
  subst hi_eq
  -- 1. Soundness of `selectRFromRows`:
  have hR_all : rUrat.valid = true ∧ (41 / 20 : ℝ) ≤ rUrat.toReal ∧ rUrat.toReal ≤ 5 / 2 ∧
      (∀ᵐ x ∂(P : Measure ℝ), |x| ≤ rUrat.toReal) := by
    rw [← hr_eq]
    set dfltR : URat := if Nat.beq n 5 then ⟨99, 40⟩ else ⟨5, 2⟩
    have hdflt : dfltR.valid = true ∧ (41 / 20 : ℝ) ≤ dfltR.toReal ∧ dfltR.toReal ≤ 5 / 2 ∧
        (∀ᵐ x ∂(P : Measure ℝ), |x| ≤ dfltR.toReal) := by
      unfold StepSupportAtN at hsupp
      by_cases hn5eq : n = 5
      · subst hn5eq
        have hbt : Nat.beq 5 5 = true := by decide
        simp only [dfltR, hbt, ↓reduceIte] at hsupp ⊢
        exact ⟨by decide, by unfold URat.toReal; norm_num, by unfold URat.toReal; norm_num,
          by simpa [URat.toReal] using hsupp.2.2.2⟩
      · have hbeq_f : Nat.beq n 5 = false := by
          interval_cases n <;> first | contradiction | decide
        simp only [dfltR, hn5eq, hbeq_f, Bool.false_eq_true, ↓reduceIte] at hsupp ⊢
        exact ⟨by decide, by unfold URat.toReal; norm_num, by unfold URat.toReal; norm_num,
          by simpa [URat.toReal] using hsupp.2.2⟩
    suffices hgo : ∀ (rs : List HighStripRowSpec),
        (∀ r ∈ rs, r ∈ fiveToNineHighTable n) →
        let outR := selectRFromRows ruCHi dfltR rs
        outR.valid = true ∧ (41 / 20 : ℝ) ≤ outR.toReal ∧ outR.toReal ≤ 5 / 2 ∧
          (∀ᵐ x ∂(P : Measure ℝ), |x| ≤ outR.toReal) from
      hgo (fiveToNineHighTable n) fun _ hm => hm
    intro rs hrs
    induction rs with
    | nil => exact hdflt
    | cons r rest ih =>
      unfold selectRFromRows
      by_cases hle : SInt.ble ruCHi (DInterval.ofURat r.ru).lo = true
      · simp only [hle, ↓reduceIte]
        have hr_mem := hrs r (List.Mem.head _)
        have hchk := fiveToNineHighTable_all_checked hn5 hn9 r hr_mem
        obtain ⟨hr_n, hR_v, hR_lo, hR_hi, hR_imp⟩ := row_support_of_stepSupportAtN hn5 hn9 hsupp hr_mem
        have hru_v : r.ru.valid = true := by
          interval_cases n <;> {
            simp only [fiveToNineHighTable, List.mem_cons, List.not_mem_nil, or_false] at hr_mem
            rcases hr_mem with rfl | rfl | rfl | rfl <;> decide
          }
        have hru_le : thirdAbsoluteMoment P ≤ r.ru.toReal :=
          hru.trans (((SInt.ble_iff _ _).mp hle).trans (DInterval.mem_ofURat hru_v).1)
        exact ⟨hR_v, hR_lo, hR_hi, hR_imp hru_le⟩
      · have hle_f := Bool.eq_false_iff.mpr hle
        simp only [hle_f, Bool.false_eq_true, ↓reduceIte]
        exact ih fun r' hm => hrs r' (List.Mem.tail _ hm)
  refine ⟨hR_all.1, hR_all.2.1, hR_all.2.2.1, hR_all.2.2.2, ?_⟩
  -- 2. Soundness of `maxIhighOverRows` on the active row containing `thirdAbsoluteMoment P`:
  obtain ⟨row, hrow_mem, hrow_ρ⟩ := exists_active_row_fiveToNine hP hn5 hn9 hρ_top
  obtain ⟨hrow_n, _, _, _, hrow_supp_imp⟩ := row_support_of_stepSupportAtN hn5 hn9 hsupp hrow_mem
  have hchk := fiveToNineHighTable_all_checked hn5 hn9 row hrow_mem
  have hrow_sound := checkHighStripRow4_sound (by rw [hrow_n]; exact ⟨hn5, hn9⟩)
    hchk hP (hrow_supp_imp hrow_ρ.2) hrow_ρ
  rcases hrow_sound with ⟨hrl_v, hru_v, _, hc0_v, hc1_v, hc2_v, hc3_v, _, _, hb0, hb1, hb2, hb3⟩
  set bIdx : Nat :=
    if SInt.ble gHiAbs (DInterval.ofURat ⟨9, 20⟩).lo then 6
    else if SInt.ble gHiAbs (DInterval.ofURat ⟨14, 25⟩).lo then 5
    else if SInt.ble gHiAbs (DInterval.ofURat ⟨31, 50⟩).lo then 4
    else 3
  have hcap_le : fourierHighIntegral P n ≤ (DInterval.ofURat (rowCapByBucket row bIdx)).hi.toReal := by
    rw [← hrow_n]
    dsimp [bIdx]
    by_cases hg6 : SInt.ble gHiAbs (DInterval.ofURat ⟨9, 20⟩).lo = true
    · simp only [hg6, ↓reduceIte, rowCapByBucket]
      have hg_9 : |thirdSignedMoment P| ≤ 9 / 20 :=
        hg.trans (((SInt.ble_iff _ _).mp hg6).trans (by simpa [URat.toReal] using (DInterval.mem_ofURat (q := ⟨9, 20⟩) (by decide)).1))
      exact (hb3 hg_9).trans (DInterval.mem_ofURat hc3_v).2
    · simp only [hg6, Bool.false_eq_true, ↓reduceIte]
      by_cases hg5 : SInt.ble gHiAbs (DInterval.ofURat ⟨14, 25⟩).lo = true
      · simp only [hg5, ↓reduceIte, rowCapByBucket]
        have hg_14 : |thirdSignedMoment P| ≤ 14 / 25 :=
          hg.trans (((SInt.ble_iff _ _).mp hg5).trans (by simpa [URat.toReal] using (DInterval.mem_ofURat (q := ⟨14, 25⟩) (by decide)).1))
        exact (hb2 hg_14).trans (DInterval.mem_ofURat hc2_v).2
      · simp only [hg5, Bool.false_eq_true, ↓reduceIte]
        by_cases hg4 : SInt.ble gHiAbs (DInterval.ofURat ⟨31, 50⟩).lo = true
        · simp only [hg4, ↓reduceIte, rowCapByBucket]
          have hg_31 : |thirdSignedMoment P| ≤ 31 / 50 :=
            hg.trans (((SInt.ble_iff _ _).mp hg4).trans (by simpa [URat.toReal] using (DInterval.mem_ofURat (q := ⟨31, 50⟩) (by decide)).1))
          exact (hb1 hg_31).trans (DInterval.mem_ofURat hc1_v).2
        · simp only [hg4, Bool.false_eq_true, ↓reduceIte, rowCapByBucket]
          exact hb0.trans (DInterval.mem_ofURat hc0_v).2
  have hoverlap : (!SInt.blt ruCHi (DInterval.ofURat row.rl).lo &&
      !SInt.blt (DInterval.ofURat row.ru).hi rlLo) = true := by
    simp only [Bool.and_eq_true, Bool.not_eq_true']
    refine ⟨?_, ?_⟩
    · apply Bool.eq_false_iff.mpr; intro hlt
      have := (SInt.blt_iff _ _).mp hlt
      linarith [(DInterval.mem_ofURat hrl_v).1, hrow_ρ.1, hru]
    · apply Bool.eq_false_iff.mpr; intro hlt
      have := (SInt.blt_iff _ _).mp hlt
      linarith [(DInterval.mem_ofURat hru_v).2, hrow_ρ.2, hrl]
  have hsome_of_mem : ∀ (xs : List HighStripRowSpec),
      row ∈ xs → (maxIhighOverRows rlLo ruCHi bIdx xs).isSome = true := by
    intro xs hmem_xs
    induction xs with
    | nil => cases hmem_xs
    | cons x restx ihx =>
      unfold maxIhighOverRows
      dsimp only
      rcases List.mem_cons.mp hmem_xs with rfl | hrx
      · simp only [hoverlap, ↓reduceIte]
        cases maxIhighOverRows rlLo ruCHi bIdx restx <;> rfl
      · split_ifs
        · cases maxIhighOverRows rlLo ruCHi bIdx restx <;> rfl
        · exact ihx hrx
  suffices hmem_max : ∀ (rs : List HighStripRowSpec) (out : SInt),
      row ∈ rs → maxIhighOverRows rlLo ruCHi bIdx rs = some out →
      (DInterval.ofURat (rowCapByBucket row bIdx)).hi.toReal ≤ out.toReal from
    hcap_le.trans (hmem_max (fiveToNineHighTable n) iHi0 hrow_mem hmax_eq)
  intro rs
  induction rs with
  | nil => intro _ hm; cases hm
  | cons r rest ih =>
    intro out hm hmx
    unfold maxIhighOverRows at hmx
    dsimp only at hmx
    rcases List.mem_cons.mp hm with rfl | hrest
    · simp only [hoverlap, ↓reduceIte] at hmx
      cases hmr : maxIhighOverRows rlLo ruCHi bIdx rest with
      | none =>
        rw [hmr] at hmx; injection hmx with heq; subst heq; exact le_rfl
      | some prev =>
        rw [hmr] at hmx; injection hmx with heq; subst heq
        rw [SInt.toReal_max]; exact le_max_left _ _
    · split_ifs at hmx
      · cases hmr : maxIhighOverRows rlLo ruCHi bIdx rest with
        | none =>
          have hsm := hsome_of_mem rest hrest
          rw [hmr] at hsm; cases hsm
        | some prev =>
          rw [hmr] at hmx; injection hmx with heq; subst heq
          rw [SInt.toReal_max]; exact (ih prev hrest hmr).trans (le_max_right _ _)
      · exact ih out hrest hmx

theorem compRadialM4M5DI_sound {rI ruI m4I m5I : DInterval} {R ru : ℝ}
    (h : compRadialM4M5DI rI ruI = some (m4I, m5I))
    (hr : rI.mem R) (hru : ruI.mem ru) (hru1 : 1 ≤ ru) :
    m4I.mem (compensatedRadialM4 R ru) ∧ m5I.mem (compensatedRadialM5 R ru) := by
  unfold compRadialM4M5DI at h
  obtain ⟨hpg, h⟩ := guard_cond_eq_some h
  simp only [forceHighDI_eq, Option.some.injEq, Prod.mk.injEq] at h
  rcases h with ⟨hm4_eq, hm5_eq⟩
  subst hm4_eq; subst hm5_eq
  have h1 : (DInterval.ofNat 1).mem (1 : ℝ) := by simpa using DInterval.mem_ofNat 1
  have hhalf : (DInterval.ofURat ⟨1, 2⟩).mem (1 / 2 : ℝ) := by
    simpa [URat.toReal] using DInterval.mem_ofURat (q := ⟨1, 2⟩) (by decide)
  have h3half : (DInterval.ofURat ⟨3, 2⟩).mem (3 / 2 : ℝ) := by
    simpa [URat.toReal] using DInterval.mem_ofURat (q := ⟨3, 2⟩) (by decide)
  have hruM1_eq : max 0 (ru - 1) = ru - 1 := max_eq_right (by linarith)
  have hruM1_m : (diMaxZero5To9 (DInterval.sub ruI (DInterval.ofNat 1))).mem (ru - 1) := by
    rw [← hruM1_eq]; exact mem_diMaxZero5To9 (DInterval.mem_sub hru h1)
  have hrph_m : (DInterval.add rI (DInterval.ofURat ⟨1, 2⟩)).mem (R + 1 / 2) :=
    DInterval.mem_add hr hhalf
  have hm4_m : (diMin5To9 (DInterval.mul rI ruI)
      (DInterval.add (DInterval.ofNat 1)
        (DInterval.mul (DInterval.divPos (DInterval.sq (DInterval.add rI (DInterval.ofNat 1)))
          (DInterval.add rI (DInterval.ofURat ⟨1, 2⟩)))
          (diMaxZero5To9 (DInterval.sub ruI (DInterval.ofNat 1)))))).mem
      (compensatedRadialM4 R ru) := by
    unfold compensatedRadialM4
    exact mem_diMin5To9 (DInterval.mem_mul hr hru)
      (DInterval.mem_add h1 (DInterval.mem_mul
        (DInterval.mem_divPos hpg (DInterval.mem_sq (DInterval.mem_add hr h1)) hrph_m) hruM1_m))
  refine ⟨hm4_m, ?_⟩
  unfold compensatedRadialM5
  have hr2 := DInterval.mem_sq hr
  have hr3 : (DInterval.mul (DInterval.sq rI) rI).mem (R ^ 3) := by
    simpa [show R ^ 2 * R = R ^ 3 by ring] using DInterval.mem_mul hr2 hr
  have hnum5 : (DInterval.add
      (DInterval.add (DInterval.add (DInterval.mul (DInterval.sq rI) rI) (DInterval.mulNat 2 (DInterval.sq rI)))
        (DInterval.mulNat 3 rI)) (DInterval.ofURat ⟨3, 2⟩)).mem
      (R ^ 3 + 2 * R ^ 2 + 3 * R + 3 / 2) :=
    DInterval.mem_add
      (DInterval.mem_add (DInterval.mem_add hr3 (by simpa using DInterval.mem_mulNat 2 hr2))
        (by simpa using DInterval.mem_mulNat 3 hr)) h3half
  exact mem_diMin5To9 (DInterval.mem_mul hr hm4_m)
    (DInterval.mem_add h1 (DInterval.mem_mul (DInterval.mem_divPos hpg hnum5 hrph_m) hruM1_m))

theorem cellKFsF5To9DI_sound {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : Nat} (hn5 : 5 ≤ n) (hn9 : n ≤ 9) (H : ℝ)
    {ruCHi gLoAbs gHiAbs iHighHi kfHi sfHi m4Hi : SInt} {rUrat : URat}
    (h : cellKFsF5To9DI n ruCHi rUrat gLoAbs gHiAbs iHighHi = some (kfHi, sfHi, m4Hi))
    (hsupp : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ rUrat.toReal)
    (hR_hi : rUrat.toReal ≤ 5 / 2)
    (hru_le : thirdAbsoluteMoment P ≤ ruCHi.toReal)
    (hru_cap : ruCHi.toReal ≤ 7 / 5)
    (hg_lo : gLoAbs.toReal ≤ |thirdSignedMoment P|)
    (hg_hi : |thirdSignedMoment P| ≤ gHiAbs.toReal)
    (hhigh : fourierHighIntegral P n ≤ iHighHi.toReal) :
    0 ≤ sfHi.toReal ∧
      compensatedRadialM4 rUrat.toReal ruCHi.toReal ≤ m4Hi.toReal ∧
      |fourierRemainderE P n H| ≤ kfHi.toReal + sfHi.toReal * |H| := by
  unfold cellKFsF5To9DI at h
  obtain ⟨hr_v, h1⟩ := guard_cond_eq_some h; clear h
  obtain ⟨⟨m4I, m5I⟩, hm45_eq, h2⟩ := Option.bind_eq_some_iff.mp h1; clear h1
  obtain ⟨⟨aHi, zHi, m6Hi⟩, hazm_eq, h3⟩ := Option.bind_eq_some_iff.mp h2; clear h2
  obtain ⟨hsqn_pg, h4⟩ := guard_cond_eq_some h3; clear h3
  simp only [forceHighSInt_eq, Option.some.injEq, Prod.mk.injEq] at h4
  rcases h4 with ⟨hkf_eq, hsf_eq, hm4_eq⟩
  subst hkf_eq; subst hsf_eq; subst hm4_eq
  set R := rUrat.toReal
  set ru_c := ruCHi.toReal
  have hr_m := DInterval.mem_ofURat hr_v
  have hru_m := ptDI_mem_self ruCHi
  have hru1 : 1 ≤ ru_c := hP.one_le_thirdAbsoluteMoment.trans hru_le
  obtain ⟨hm4_m, hm5_m⟩ := compRadialM4M5DI_sound hm45_eq hr_m hru_m hru1
  clear hm45_eq
  set M4 := compensatedRadialM4 R ru_c
  set M5 := compensatedRadialM5 R ru_c
  have hM4_0 : 0 ≤ M4 :=
    (integral_nonneg fun x : ℝ => Even.pow_nonneg (by decide) x).trans
      (hP.fourthMoment_le_compensatedRadialM4 hsupp hru_le)
  have hR1 : 1 ≤ R := hP.one_le_support_radius hsupp
  have hM4_72 : M4 ≤ 7 / 2 := by
    have h1 : M4 ≤ R * ru_c := min_le_left _ _
    have h2 : R * ru_c ≤ (5 / 2 : ℝ) * (7 / 5) := mul_le_mul hR_hi hru_cap (by linarith) (by norm_num)
    linarith
  have hlgm := fiveToNineLGMCaps_sound hn5 hn9
  dsimp only at hlgm
  rcases hlgm with ⟨hlg0_v, hlg1_v, hlg2_v, hlg3_v, hlg4_v, hlg5_v,
    hlg0_le, hlg1_le, hlg2_le, hlg3_le, hlg4_le, hlg5_le⟩
  have hsqn_m := sqrtN5To9I_mem hn5 hn9
  have hsqn_pos : 0 < (sqrtN5To9I n).lo.toReal :=
    (DInterval.posGuard_iff (ptDI (sqrtN5To9I n).lo)).mp hsqn_pg
  have hcell := hP.abs_fourierRemainderE_le_paired_finite_cell hsupp (by omega : 2 ≤ n) H
    hru_le (hru_cap.trans (by norm_num)) hg_lo hg_hi hhigh twoDivPiHi5To9I_hi_ge
    hsqn_pos hsqn_m.1 hsqn_m.2 hM4_72
    hlg0_le hlg1_le hlg2_le hlg3_le hlg4_le hlg5_le
  dsimp only at hcell
  set g := min ru_c gHiAbs.toReal
  set gl := max 0 (min g gLoAbs.toReal)
  have hg_eq : (SInt.min ruCHi gHiAbs).toReal = g := SInt.toReal_min _ _
  have hgl_eq : (SInt.maxZero (SInt.min (SInt.min ruCHi gHiAbs) gLoAbs)).toReal = gl := by
    rw [SInt.toReal_maxZero, SInt.toReal_min, hg_eq]
  set gI := ptDI (SInt.min ruCHi gHiAbs)
  set glI := ptDI (SInt.maxZero (SInt.min (SInt.min ruCHi gHiAbs) gLoAbs))
  have hg_m : gI.mem g := by rw [← hg_eq]; exact ptDI_mem_self _
  have hgl_m : glI.mem gl := by rw [← hgl_eq]; exact ptDI_mem_self _
  have hg0 : 0 ≤ g := le_min (by linarith) ((abs_nonneg _).trans hg_hi)
  have hM5_0 : 0 ≤ M5 :=
    (integral_nonneg fun x : ℝ => pow_nonneg (abs_nonneg x) 5).trans
      (hP.fifthAbsoluteMoment_le_compensatedRadialM5 hsupp hru_le)
  have hg2_m : (DInterval.sq gI).mem (g ^ 2) := DInterval.mem_sq hg_m
  -- Bound `triple ≤ (aHi.toReal, zHi.toReal, m6Hi.toReal)`:
  set triple : ℝ × ℝ × ℝ :=
    if M4 < 3 ∧ g ^ 2 < 2 ∧ 2 * g < R then
      ((2 - gl ^ 2) / 24, pairedRectZ R M4 M5 g, pairedRectM6 R M4 M5 gl g)
    else
      (max 2 (M4 - 3) / 24, (10 * g + M5) / 120, R ^ 2 * M4)
  have htr_nn : 0 ≤ triple.1 ∧ 0 ≤ triple.2.1 ∧ 0 ≤ triple.2.2 := by
    dsimp [triple]
    split_ifs with hc
    · obtain ⟨_, ha, hz, hm6, _⟩ := hP.paired_rectangle_exists_sign hsupp
        (hP.fourthMoment_le_compensatedRadialM4 hsupp hru_le) hc.1
        (hP.fifthAbsoluteMoment_le_compensatedRadialM5 hsupp hru_le)
        (le_max_left 0 _)
        (max_le (abs_nonneg _) ((min_le_right _ _).trans hg_lo))
        (le_min ((abs_thirdSignedMoment_le_thirdAbsoluteMoment P).trans hru_le) hg_hi)
        hc.2.1 hc.2.2
      exact ⟨(abs_nonneg _).trans (by simpa [pairedRectAStar] using ha),
        (abs_nonneg _).trans hz, (sixthMoment_nonneg P).trans hm6⟩
    · exact ⟨div_nonneg (le_max_of_le_left (by norm_num)) (by norm_num),
        div_nonneg (by linarith only [hg0, hM5_0]) (by norm_num),
        mul_nonneg (sq_nonneg R) hM4_0⟩
  have hazm_le : triple.1 ≤ aHi.toReal ∧ triple.2.1 ≤ zHi.toReal ∧ triple.2.2 ≤ m6Hi.toReal := by
    unfold cellAzm6BoundsDI at hazm_eq
    have h1 : (DInterval.ofNat 1).mem (1 : ℝ) := by simpa using DInterval.mem_ofNat 1
    have h2 : (DInterval.ofNat 2).mem (2 : ℝ) := by simpa using DInterval.mem_ofNat 2
    have h3 : (DInterval.ofNat 3).mem (3 : ℝ) := by simpa using DInterval.mem_ofNat 3
    have h10 : (DInterval.ofNat 10).mem (10 : ℝ) := by simpa using DInterval.mem_ofNat 10
    by_cases hbr : (SInt.blt m4I.hi (DInterval.ofNat 3).lo &&
        SInt.blt (DInterval.sq gI).hi (DInterval.ofNat 2).lo &&
        SInt.blt (DInterval.mulNat 2 gI).hi (DInterval.ofURat rUrat).lo) = true
    · simp only [hbr, ↓reduceIte] at hazm_eq
      obtain ⟨h2rg_pg, hazm_eq⟩ := guard_cond_eq_some hazm_eq
      injection hazm_eq with hazm_eq
      rcases Prod.mk.inj hazm_eq with ⟨ha_eq, hzm_eq⟩
      rcases Prod.mk.inj hzm_eq with ⟨hz_eq, hm6_eq⟩
      subst ha_eq; subst hz_eq; subst hm6_eq
      simp only [Bool.and_eq_true, SInt.blt_iff] at hbr
      rcases hbr with ⟨⟨hb_m4, hb_g2⟩, hb_2g⟩
      have h2g_hi : 2 * g ≤ (DInterval.mulNat 2 gI).hi.toReal := by
        simpa using (DInterval.mem_mulNat 2 hg_m).2
      have hreal_c : M4 < 3 ∧ g ^ 2 < 2 ∧ 2 * g < R :=
        ⟨hm4_m.2.trans_lt (hb_m4.trans_le h3.1),
         hg2_m.2.trans_lt (hb_g2.trans_le h2.1),
         h2g_hi.trans_lt (hb_2g.trans_le hr_m.1)⟩
      dsimp only [triple]
      simp only [hreal_c, and_self, ↓reduceIte]
      have ha_s := (DInterval.mem_divNat (DInterval.mem_sub h2 (DInterval.mem_sq hgl_m)) (by decide : 0 < 24)).2
      have hrg_m := DInterval.mem_sub hr_m hg_m
      have h2rg_m : (DInterval.mulNat 2 (DInterval.sub (DInterval.ofURat rUrat) gI)).mem (2 * (R - g)) := by
        simpa using DInterval.mem_mulNat 2 hrg_m
      have h10m2_m := DInterval.mem_sub h10 (by simpa using DInterval.mem_mulNat 2 hm4_m)
      have htStar_m := mem_diMin5To9 hg_m (DInterval.mem_divPos h2rg_pg h10m2_m h2rg_m)
      have hzQ_m := DInterval.mem_sub
        (DInterval.mem_add (DInterval.mem_mul hr_m (DInterval.mem_sub hm4_m h1))
          (DInterval.mem_mul h10m2_m htStar_m))
        (DInterval.mem_mul hrg_m (DInterval.mem_sq htStar_m))
      have hz_s := (DInterval.mem_divNat
        (mem_diMin5To9 (DInterval.mem_add hm5_m (by simpa using DInterval.mem_mulNat 10 hg_m)) hzQ_m)
        (by decide : 0 < 120)).2
      have hpoly_m : (DInterval.add
          (DInterval.add (DInterval.add (DInterval.sq (DInterval.ofURat rUrat))
            (DInterval.mulNat 2 (DInterval.mul (DInterval.ofURat rUrat) gI)))
            (DInterval.mulNat 3 (DInterval.sq gI))) (DInterval.ofNat 2)).mem
          (R ^ 2 + 2 * R * g + 3 * g ^ 2 + 2) := by
        simpa [mul_assoc] using DInterval.mem_add
          (DInterval.mem_add (DInterval.mem_add (DInterval.mem_sq hr_m)
            (by simpa using DInterval.mem_mulNat 2 (DInterval.mem_mul hr_m hg_m)))
            (by simpa using DInterval.mem_mulNat 3 hg2_m)) h2
      have hm4ex_m := mem_diMaxZero5To9 (DInterval.mem_sub (DInterval.mem_sub hm4_m h1) (DInterval.mem_sq hgl_m))
      have hm6b_m := DInterval.mem_add
        (DInterval.mem_add (DInterval.mem_add h1 (by simpa using DInterval.mem_mulNat 3 hg2_m))
          (by simpa [show (g ^ 2) ^ 2 = g ^ 4 by ring] using DInterval.mem_sq hg2_m))
        (DInterval.mem_mul hpoly_m hm4ex_m)
      refine ⟨ha_s, ?_, ?_⟩
      · rw [SInt.toReal_maxZero]; exact (hz_s.trans (le_max_right 0 _))
      · rw [SInt.toReal_min]; unfold pairedRectM6
        refine min_le_min (DInterval.mem_mul hr_m hm5_m).2 ?_
        have hpoly_nn : 0 ≤ R ^ 2 + 2 * R * g + 3 * g ^ 2 + 2 := by positivity
        have hex_le : M4 - 1 - gl ^ 2 ≤ max 0 (M4 - 1 - gl ^ 2) := le_max_right 0 _
        have hpm := mul_le_mul_of_nonneg_left hex_le hpoly_nn
        linarith [hpm, hm6b_m.2]
    · have hbr_f := Bool.eq_false_iff.mpr hbr
      simp only [hbr_f, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hazm_eq
      rcases hazm_eq with ⟨ha_eq, hz_eq, hm6_eq⟩
      subst ha_eq; subst hz_eq; subst hm6_eq
      have ha_fb := (DInterval.mem_divNat (mem_diMax5To9 h2 (DInterval.mem_sub hm4_m h3)) (by decide : 0 < 24)).2
      have hz_fb := (DInterval.mem_divNat (DInterval.mem_add (by simpa using DInterval.mem_mulNat 10 hg_m) hm5_m) (by decide : 0 < 120)).2
      have hm6_fb := (DInterval.mem_mul (DInterval.mem_sq hr_m) hm4_m).2
      dsimp only [triple]
      split_ifs with hc
      · refine ⟨?_, ?_, ?_⟩
        · have : (2 - gl ^ 2) / 24 ≤ max 2 (M4 - 3) / 24 :=
            div_le_div_of_nonneg_right ((by nlinarith [sq_nonneg gl] : 2 - gl ^ 2 ≤ 2).trans (le_max_left _ _)) (by positivity)
          exact this.trans ha_fb
        · unfold pairedRectZ; dsimp only
          refine (div_le_div_of_nonneg_right ?_ (by norm_num : (0 : ℝ) ≤ 120)).trans hz_fb
          exact (min_le_left _ _).trans_eq (add_comm _ _)
        · unfold pairedRectM6
          have h2m : R * M5 ≤ R ^ 2 * M4 := by
            rw [show R ^ 2 * M4 = R * (R * M4) by ring]
            exact mul_le_mul_of_nonneg_left (by dsimp [M5, compensatedRadialM5]; exact min_le_left _ _)
              (by linarith only [hR1])
          exact (min_le_left _ _).trans (h2m.trans hm6_fb)
      · exact ⟨ha_fb, hz_fb, hm6_fb⟩
  clear hazm_eq
  -- Monotonicity of `E_low`, `B_low`, `L0`, `LH`, `L2`, `KF`, `sF` in `(A_low, Z_low, M6)`:
  have hhalf : (DInterval.ofURat ⟨1, 2⟩).mem (1 / 2 : ℝ) := by
    simpa [URat.toReal] using DInterval.mem_ofURat (q := ⟨1, 2⟩) (by decide)
  have heHi : pairedLowE triple.2.2 g ≤
      (DInterval.add (DInterval.add (DInterval.divNat (ptDI m6Hi) 720) (DInterval.divNat (DInterval.sq gI) 72))
        (DInterval.divNat (DInterval.pow (DInterval.add (DInterval.ofURat ⟨1, 2⟩)
          (DInterval.divNat (DInterval.sq gI) 144)) 3) 5)).hi.toReal := by
    unfold pairedLowE
    have hm := (DInterval.mem_add
      (DInterval.mem_add (DInterval.mem_divNat (ptDI_mem_self m6Hi) (by decide : 0 < 720))
        (DInterval.mem_divNat hg2_m (by decide : 0 < 72)))
      (DInterval.mem_divNat (DInterval.mem_pow (DInterval.mem_add hhalf (DInterval.mem_divNat hg2_m (by decide : 0 < 144))) 3)
        (by decide : 0 < 5))).2
    linarith only [hazm_le.2.2, hm]
  generalize heHi_def : (DInterval.add (DInterval.add (DInterval.divNat (ptDI m6Hi) 720) (DInterval.divNat (DInterval.sq gI) 72))
    (DInterval.divNat (DInterval.pow (DInterval.add (DInterval.ofURat ⟨1, 2⟩)
      (DInterval.divNat (DInterval.sq gI) 144)) 3) 5)).hi = eHi at heHi ⊢
  clear heHi_def
  have hbHi : pairedLowB triple.1 triple.2.1 triple.2.2 g ≤
      (DInterval.add (DInterval.add (ptDI aHi) (DInterval.divNat (ptDI zHi) 2))
        (DInterval.divNat (ptDI eHi) 4)).hi.toReal := by
    unfold pairedLowB
    have hm := (DInterval.mem_add (DInterval.mem_add (ptDI_mem_self aHi)
      (DInterval.mem_divNat (ptDI_mem_self zHi) (by decide : 0 < 2)))
      (DInterval.mem_divNat (ptDI_mem_self eHi) (by decide : 0 < 4))).2
    linarith only [hazm_le.1, hazm_le.2.1, heHi, hm]
  generalize hbHi_def : (DInterval.add (DInterval.add (ptDI aHi) (DInterval.divNat (ptDI zHi) 2))
    (DInterval.divNat (ptDI eHi) 4)).hi = bHi at hbHi ⊢
  clear hbHi_def
  have hb0_nn : 0 ≤ pairedLowB triple.1 triple.2.1 triple.2.2 g := by
    unfold pairedLowB pairedLowE
    have := htr_nn.1; have := htr_nn.2.1; have := htr_nn.2.2
    positivity
  have hnn1 : ((Nat.mul n (Nat.sub n 1) : Nat) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
    change ((n * (n - 1) : ℕ) : ℝ) = _; push_cast [Nat.cast_sub (by omega : 1 ≤ n)]; ring
  have hn2_eq : ((Nat.mul n n : Nat) : ℝ) = (n : ℝ) ^ 2 := by
    change ((n * n : ℕ) : ℝ) = _; push_cast; ring
  have hn3_eq : ((Nat.mul (Nat.mul n n) n : Nat) : ℝ) = (n : ℝ) ^ 3 := by
    change ((n * n * n : ℕ) : ℝ) = _; push_cast; ring
  set lgmSpec := fiveToNineLGMCaps n
  have hsqnHi_nn : 0 ≤ (sqrtN5To9I n).hi.toReal := (Real.sqrt_nonneg _).trans hsqn_m.2
  have hl0_le :
      (sqrtN5To9I n).hi.toReal * ((n : ℝ) * triple.2.1 * lgmSpec.lg2_nm1.toReal +
        ((n : ℝ) * ((n : ℝ) - 1) * triple.1 * g / 6) * lgmSpec.lg4_nm1.toReal +
        ((n : ℝ) ^ 3 * g ^ 3 / 1296) * lgmSpec.lg6_n.toReal) ≤
      (DInterval.mul (ptDI (sqrtN5To9I n).hi)
        (DInterval.add
          (DInterval.add (DInterval.mulNat n (DInterval.mul (ptDI zHi) (DInterval.ofURat lgmSpec.lg2_nm1)))
            (DInterval.mul (DInterval.divNat (DInterval.mulNat (Nat.mul n (Nat.sub n 1))
              (DInterval.mul (ptDI aHi) gI)) 6) (DInterval.ofURat lgmSpec.lg4_nm1)))
          (DInterval.mul (DInterval.divNat (DInterval.mulNat (Nat.mul (Nat.mul n n) n)
            (DInterval.pow gI 3)) 1296) (DInterval.ofURat lgmSpec.lg6_n)))).hi.toReal := by
    have hm1 := DInterval.mem_mulNat n (DInterval.mem_mul (ptDI_mem_self zHi) (DInterval.mem_ofURat hlg0_v))
    have hm2 := DInterval.mem_mul (DInterval.mem_divNat
      (DInterval.mem_mulNat (Nat.mul n (Nat.sub n 1)) (DInterval.mem_mul (ptDI_mem_self aHi) hg_m))
      (by decide : 0 < 6)) (DInterval.mem_ofURat hlg1_v)
    have hm3 := DInterval.mem_mul (DInterval.mem_divNat
      (DInterval.mem_mulNat (Nat.mul (Nat.mul n n) n) (DInterval.mem_pow hg_m 3))
      (by decide : 0 < 1296)) (DInterval.mem_ofURat hlg2_v)
    have hm := (DInterval.mem_mul (ptDI_mem_self (sqrtN5To9I n).hi)
      (DInterval.mem_add (DInterval.mem_add hm1 hm2) hm3)).2
    rw [hnn1, hn3_eq] at hm
    have ht1 : (n : ℝ) * triple.2.1 * lgmSpec.lg2_nm1.toReal ≤
        (n : ℝ) * (zHi.toReal * lgmSpec.lg2_nm1.toReal) :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hazm_le.2.1 (Nat.cast_nonneg n))
        lgmSpec.lg2_nm1.toReal_nonneg).trans_eq (mul_assoc _ _ _)
    have ht2 : ((n : ℝ) * ((n : ℝ) - 1) * triple.1 * g / 6) * lgmSpec.lg4_nm1.toReal ≤
        ((n : ℝ) * ((n : ℝ) - 1) * (aHi.toReal * g) / 6) * lgmSpec.lg4_nm1.toReal := by
      have hn1_nn : 0 ≤ (n : ℝ) * ((n : ℝ) - 1) :=
        mul_nonneg (Nat.cast_nonneg n)
          (by have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
              linarith)
      rw [show (n : ℝ) * ((n : ℝ) - 1) * (aHi.toReal * g) = (n : ℝ) * ((n : ℝ) - 1) * aHi.toReal * g by ring]
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hazm_le.1 hn1_nn) hg0)
          (by norm_num : (0 : ℝ) ≤ 6))
        lgmSpec.lg4_nm1.toReal_nonneg
    exact (mul_le_mul_of_nonneg_left (by linarith only [ht1, ht2]) hsqnHi_nn).trans hm
  generalize hl0_def : (DInterval.mul (ptDI (sqrtN5To9I n).hi)
    (DInterval.add
      (DInterval.add (DInterval.mulNat n (DInterval.mul (ptDI zHi) (DInterval.ofURat lgmSpec.lg2_nm1)))
        (DInterval.mul (DInterval.divNat (DInterval.mulNat (Nat.mul n (Nat.sub n 1))
          (DInterval.mul (ptDI aHi) gI)) 6) (DInterval.ofURat lgmSpec.lg4_nm1)))
      (DInterval.mul (DInterval.divNat (DInterval.mulNat (Nat.mul (Nat.mul n n) n)
        (DInterval.pow gI 3)) 1296) (DInterval.ofURat lgmSpec.lg6_n)))).hi = l0Hi at hl0_le ⊢
  clear hl0_def
  have hlh_nn : 0 ≤ (sqrtN5To9I n).hi.toReal * ((n : ℝ) * triple.1 * lgmSpec.lg2_nm1.toReal +
      ((n : ℝ) ^ 2 * g ^ 2 / 72) * lgmSpec.lg4_n.toReal) := by
    have := htr_nn.1; have := lgmSpec.lg2_nm1.toReal_nonneg; have := lgmSpec.lg4_n.toReal_nonneg
    positivity
  have hlh_le :
      (sqrtN5To9I n).hi.toReal * ((n : ℝ) * triple.1 * lgmSpec.lg2_nm1.toReal +
        ((n : ℝ) ^ 2 * g ^ 2 / 72) * lgmSpec.lg4_n.toReal) ≤
      (DInterval.mul (ptDI (sqrtN5To9I n).hi)
        (DInterval.add (DInterval.mulNat n (DInterval.mul (ptDI aHi) (DInterval.ofURat lgmSpec.lg2_nm1)))
          (DInterval.mul (DInterval.divNat (DInterval.mulNat (Nat.mul n n) (DInterval.sq gI)) 72)
            (DInterval.ofURat lgmSpec.lg4_n)))).hi.toReal := by
    have hm1 := DInterval.mem_mulNat n (DInterval.mem_mul (ptDI_mem_self aHi) (DInterval.mem_ofURat hlg0_v))
    have hm2 := DInterval.mem_mul (DInterval.mem_divNat
      (DInterval.mem_mulNat (Nat.mul n n) hg2_m) (by decide : 0 < 72)) (DInterval.mem_ofURat hlg3_v)
    have hm := (DInterval.mem_mul (ptDI_mem_self (sqrtN5To9I n).hi) (DInterval.mem_add hm1 hm2)).2
    rw [hn2_eq] at hm
    have ht1 : (n : ℝ) * triple.1 * lgmSpec.lg2_nm1.toReal ≤
        (n : ℝ) * (aHi.toReal * lgmSpec.lg2_nm1.toReal) :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hazm_le.1 (Nat.cast_nonneg n))
        lgmSpec.lg2_nm1.toReal_nonneg).trans_eq (mul_assoc _ _ _)
    exact (mul_le_mul_of_nonneg_left (by linarith only [ht1]) hsqnHi_nn).trans hm
  generalize hlh_def : (DInterval.mul (ptDI (sqrtN5To9I n).hi)
    (DInterval.add (DInterval.mulNat n (DInterval.mul (ptDI aHi) (DInterval.ofURat lgmSpec.lg2_nm1)))
      (DInterval.mul (DInterval.divNat (DInterval.mulNat (Nat.mul n n) (DInterval.sq gI)) 72)
        (DInterval.ofURat lgmSpec.lg4_n)))).hi = lhHi at hlh_le ⊢
  clear hlh_def
  have hl2_le :
      (n : ℝ) * ((n : ℝ) * pairedLowE triple.2.2 g * lgmSpec.lg3_nm1.toReal +
        ((n : ℝ) * ((n : ℝ) - 1) * (pairedLowB triple.1 triple.2.1 triple.2.2 g) ^ 2 / 2) *
          lgmSpec.lg5_min.toReal) ≤
      (DInterval.mulNat n
        (DInterval.add (DInterval.mulNat n (DInterval.mul (ptDI eHi) (DInterval.ofURat lgmSpec.lg3_nm1)))
          (DInterval.mul (DInterval.divNat (DInterval.mulNat (Nat.mul n (Nat.sub n 1))
            (DInterval.sq (ptDI bHi))) 2) (DInterval.ofURat lgmSpec.lg5_min)))).hi.toReal := by
    have hm1 := DInterval.mem_mulNat n (DInterval.mem_mul (ptDI_mem_self eHi) (DInterval.mem_ofURat hlg4_v))
    have hm2 := DInterval.mem_mul (DInterval.mem_divNat
      (DInterval.mem_mulNat (Nat.mul n (Nat.sub n 1)) (DInterval.mem_sq (ptDI_mem_self bHi)))
      (by decide : 0 < 2)) (DInterval.mem_ofURat hlg5_v)
    have hm := (DInterval.mem_mulNat n (DInterval.mem_add hm1 hm2)).2
    rw [hnn1] at hm
    have ht1 : (n : ℝ) * pairedLowE triple.2.2 g * lgmSpec.lg3_nm1.toReal ≤
        (n : ℝ) * (eHi.toReal * lgmSpec.lg3_nm1.toReal) :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left heHi (Nat.cast_nonneg n))
        lgmSpec.lg3_nm1.toReal_nonneg).trans_eq (mul_assoc _ _ _)
    have hn1_nn : 0 ≤ (n : ℝ) * ((n : ℝ) - 1) :=
      mul_nonneg (Nat.cast_nonneg n)
        (by have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
            linarith)
    have hsq_b : (pairedLowB triple.1 triple.2.1 triple.2.2 g) ^ 2 ≤ bHi.toReal ^ 2 :=
      pow_le_pow_left₀ hb0_nn hbHi 2
    have ht2 : ((n : ℝ) * ((n : ℝ) - 1) * (pairedLowB triple.1 triple.2.1 triple.2.2 g) ^ 2 / 2) *
          lgmSpec.lg5_min.toReal ≤
        ((n : ℝ) * ((n : ℝ) - 1) * bHi.toReal ^ 2 / 2) * lgmSpec.lg5_min.toReal :=
      mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq_b hn1_nn) (by norm_num : (0 : ℝ) ≤ 2))
        lgmSpec.lg5_min.toReal_nonneg
    exact (mul_le_mul_of_nonneg_left (add_le_add ht1 ht2) (Nat.cast_nonneg n)).trans hm
  generalize hl2_def : (DInterval.mulNat n
    (DInterval.add (DInterval.mulNat n (DInterval.mul (ptDI eHi) (DInterval.ofURat lgmSpec.lg3_nm1)))
      (DInterval.mul (DInterval.divNat (DInterval.mulNat (Nat.mul n (Nat.sub n 1))
        (DInterval.sq (ptDI bHi))) 2) (DInterval.ofURat lgmSpec.lg5_min)))).hi = l2Hi at hl2_le ⊢
  clear hl2_def
  have hpi_hi := ptDI_mem_self twoDivPiHi5To9I.hi
  have hpi_m : twoDivPiHi5To9I.mem twoDivPiHi5To9I.hi.toReal := by
    refine ⟨?_, le_rfl⟩
    have hm := DInterval.mem_ofURat (q := ⟨63661978, 100000000⟩) (by decide)
    exact hm.1.trans hm.2
  have hsf_le : twoDivPiHi5To9I.hi.toReal * ((sqrtN5To9I n).hi.toReal *
      ((n : ℝ) * triple.1 * lgmSpec.lg2_nm1.toReal + ((n : ℝ) ^ 2 * g ^ 2 / 72) * lgmSpec.lg4_n.toReal)) ≤
      (DInterval.mul twoDivPiHi5To9I (ptDI lhHi)).hi.toReal := by
    have hm := (DInterval.mem_mul hpi_m (ptDI_mem_self lhHi)).2
    have hpi_nn : 0 ≤ twoDivPiHi5To9I.hi.toReal := (by positivity : 0 ≤ 2 / Real.pi).trans twoDivPiHi5To9I_hi_ge
    exact (mul_le_mul_of_nonneg_left hlh_le hpi_nn).trans hm
  have hsf_nn : 0 ≤ (DInterval.mul twoDivPiHi5To9I (ptDI lhHi)).hi.toReal := by
    have hpi_nn : 0 ≤ twoDivPiHi5To9I.hi.toReal := (by positivity : 0 ≤ 2 / Real.pi).trans twoDivPiHi5To9I_hi_ge
    exact (mul_nonneg hpi_nn hlh_nn).trans hsf_le
  have hkf_le :
      twoDivPiHi5To9I.hi.toReal *
        (((sqrtN5To9I n).hi.toReal * ((n : ℝ) * triple.2.1 * lgmSpec.lg2_nm1.toReal +
            ((n : ℝ) * ((n : ℝ) - 1) * triple.1 * g / 6) * lgmSpec.lg4_nm1.toReal +
            ((n : ℝ) ^ 3 * g ^ 3 / 1296) * lgmSpec.lg6_n.toReal)) +
          (sqrtN5To9I n).hi.toReal * iHighHi.toReal +
          ((n : ℝ) * ((n : ℝ) * pairedLowE triple.2.2 g * lgmSpec.lg3_nm1.toReal +
            ((n : ℝ) * ((n : ℝ) - 1) * (pairedLowB triple.1 triple.2.1 triple.2.2 g) ^ 2 / 2) *
              lgmSpec.lg5_min.toReal)) / (sqrtN5To9I n).lo.toReal) ≤
      (DInterval.mul twoDivPiHi5To9I
        (DInterval.add
          (DInterval.add (ptDI l0Hi) (DInterval.mul (ptDI (sqrtN5To9I n).hi) (ptDI iHighHi)))
          (DInterval.divPos (ptDI l2Hi) (ptDI (sqrtN5To9I n).lo)))).hi.toReal := by
    have hm := (DInterval.mem_mul hpi_m
      (DInterval.mem_add
        (DInterval.mem_add (ptDI_mem_self l0Hi)
          (DInterval.mem_mul (ptDI_mem_self (sqrtN5To9I n).hi) (ptDI_mem_self iHighHi)))
        (DInterval.mem_divPos hsqn_pg (ptDI_mem_self l2Hi) (ptDI_mem_self (sqrtN5To9I n).lo)))).2
    have hpi_nn : 0 ≤ twoDivPiHi5To9I.hi.toReal := (by positivity : 0 ≤ 2 / Real.pi).trans twoDivPiHi5To9I_hi_ge
    have hl2_div :
        ((n : ℝ) * ((n : ℝ) * pairedLowE triple.2.2 g * lgmSpec.lg3_nm1.toReal +
          ((n : ℝ) * ((n : ℝ) - 1) * (pairedLowB triple.1 triple.2.1 triple.2.2 g) ^ 2 / 2) *
            lgmSpec.lg5_min.toReal)) / (sqrtN5To9I n).lo.toReal ≤
        l2Hi.toReal / (sqrtN5To9I n).lo.toReal :=
      div_le_div_of_nonneg_right hl2_le hsqn_pos.le
    exact (mul_le_mul_of_nonneg_left (by linarith only [hl0_le, hl2_div]) hpi_nn).trans hm
  refine ⟨hsf_nn, hm4_m.2, ?_⟩
  have hmul_H := mul_le_mul_of_nonneg_right hsf_le (abs_nonneg H)
  exact hcell.trans (add_le_add hkf_le hmul_H)

private theorem jointProdHi5To9DI_sound (aLo aHi bLo bHi : SInt) :
    jointProductUpper aLo.toReal aHi.toReal bLo.toReal bHi.toReal ≤
      (jointProdHi5To9DI aLo aHi bLo bHi).toReal := by
  unfold jointProductUpper jointProdHi5To9DI
  simp only [SInt.toReal_max]
  exact max_le_max
    (max_le_max (DInterval.mem_mul (ptDI_mem_self aLo) (ptDI_mem_self bLo)).2
      (DInterval.mem_mul (ptDI_mem_self aLo) (ptDI_mem_self bHi)).2)
    (max_le_max (DInterval.mem_mul (ptDI_mem_self aHi) (ptDI_mem_self bLo)).2
      (DInterval.mem_mul (ptDI_mem_self aHi) (ptDI_mem_self bHi)).2)

private theorem sidePriceLo5To9DI_sound {aI bI : DInterval} {a b : ℝ}
    (ha : aI.mem a) (hb : bI.mem b) :
    (sidePriceLo5To9DI aI bI).toReal ≤ sidePriceReal a b := by
  unfold sidePriceLo5To9DI sidePriceReal
  by_cases hpg : aI.posGuard = true
  · simp only [hpg, ↓reduceIte]
    have ha_pos : 0 < a := ((DInterval.posGuard_iff aI).mp hpg).trans_le ha.1
    simp only [ha_pos, ↓reduceIte]
    exact (DInterval.mem_divPos hpg (DInterval.mem_sq (mem_diMaxZero5To9 hb)) ha).1
  · have hpg_f := Bool.eq_false_iff.mpr hpg
    simp only [hpg_f, Bool.false_eq_true, ↓reduceIte, SInt.toReal_zero]
    split_ifs with ha_pos
    · positivity
    · exact le_rfl

private theorem fourCornerB_mono_box {k0 k1 kL kH u0 u1 uH c : ℝ}
    (hkL : k0 ≤ kL) (hk_ord : kL ≤ kH) (hkH : kH ≤ k1)
    (hu_ord : u0 ≤ u1) (huH : u1 ≤ uH) :
    fourCornerB kL kH u0 u1 0 c ≤ fourCornerB k0 k1 u0 uH 0 c := by
  unfold fourCornerB
  set B := max (max (max |c * k0 + 0 * u0| |c * k0 + (2 / 5 : ℝ) * u0|)
      (max |c * k0 + 0 * uH| |c * k0 + (2 / 5 : ℝ) * uH|))
    (max (max |c * k1 + 0 * u0| |c * k1 + (2 / 5 : ℝ) * u0|)
      (max |c * k1 + 0 * uH| |c * k1 + (2 / 5 : ℝ) * uH|))
  have hseg_u : ∀ k ψ : ℝ, |c * k + ψ * u0| ≤ B → |c * k + ψ * uH| ≤ B →
      ∀ u ∈ Icc u0 uH, |c * k + ψ * u| ≤ B := by
    intro k ψ h0 h1 u hu
    rcases eq_or_lt_of_le (hu.1.trans hu.2) with heq | hlt
    · have : u = u0 := by linarith [hu.1, hu.2]
      rwa [this]
    · set t := (u - u0) / (uH - u0)
      have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hu.1) (sub_pos.mpr hlt).le
      have ht1 : 0 ≤ 1 - t := by
        have : 1 - t = (uH - u) / (uH - u0) := by dsimp [t]; field_simp [(sub_pos.mpr hlt).ne']; ring
        rw [this]; exact div_nonneg (sub_nonneg.mpr hu.2) (sub_pos.mpr hlt).le
      have hid : c * k + ψ * u = (1 - t) * (c * k + ψ * u0) + t * (c * k + ψ * uH) := by
        dsimp [t]; field_simp [(sub_pos.mpr hlt).ne']; ring
      rw [hid]
      have h1a : |(1 - t) * (c * k + ψ * u0)| = (1 - t) * |c * k + ψ * u0| := by
        rw [abs_mul, abs_of_nonneg ht1]
      have h2a : |t * (c * k + ψ * uH)| = t * |c * k + ψ * uH| := by
        rw [abs_mul, abs_of_nonneg ht0]
      have habs := abs_add_le ((1 - t) * (c * k + ψ * u0)) (t * (c * k + ψ * uH))
      have m1 := mul_le_mul_of_nonneg_left h0 ht1
      have m2 := mul_le_mul_of_nonneg_left h1 ht0
      linarith
  have hseg_k : ∀ u ψ : ℝ, |c * k0 + ψ * u| ≤ B → |c * k1 + ψ * u| ≤ B →
      ∀ k ∈ Icc k0 k1, |c * k + ψ * u| ≤ B := by
    intro u ψ h0 h1 k hk
    rcases eq_or_lt_of_le (hk.1.trans hk.2) with heq | hlt
    · have : k = k0 := by linarith [hk.1, hk.2]
      rwa [this]
    · set t := (k - k0) / (k1 - k0)
      have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hk.1) (sub_pos.mpr hlt).le
      have ht1 : 0 ≤ 1 - t := by
        have : 1 - t = (k1 - k) / (k1 - k0) := by dsimp [t]; field_simp [(sub_pos.mpr hlt).ne']; ring
        rw [this]; exact div_nonneg (sub_nonneg.mpr hk.2) (sub_pos.mpr hlt).le
      have hid : c * k + ψ * u = (1 - t) * (c * k0 + ψ * u) + t * (c * k1 + ψ * u) := by
        dsimp [t]; field_simp [(sub_pos.mpr hlt).ne']; ring
      rw [hid]
      have h1a : |(1 - t) * (c * k0 + ψ * u)| = (1 - t) * |c * k0 + ψ * u| := by
        rw [abs_mul, abs_of_nonneg ht1]
      have h2a : |t * (c * k1 + ψ * u)| = t * |c * k1 + ψ * u| := by
        rw [abs_mul, abs_of_nonneg ht0]
      have habs := abs_add_le ((1 - t) * (c * k0 + ψ * u)) (t * (c * k1 + ψ * u))
      have m1 := mul_le_mul_of_nonneg_left h0 ht1
      have m2 := mul_le_mul_of_nonneg_left h1 ht0
      linarith
  have hk0_u0_0 : |c * k0 + 0 * u0| ≤ B :=
    ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)
  have hk0_u0_1 : |c * k0 + (2 / 5 : ℝ) * u0| ≤ B :=
    ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)
  have hk0_uH_0 : |c * k0 + 0 * uH| ≤ B :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
  have hk0_uH_1 : |c * k0 + (2 / 5 : ℝ) * uH| ≤ B :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
  have hk1_u0_0 : |c * k1 + 0 * u0| ≤ B :=
    ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
  have hk1_u0_1 : |c * k1 + (2 / 5 : ℝ) * u0| ≤ B :=
    ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
  have hk1_uH_0 : |c * k1 + 0 * uH| ≤ B :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hk1_uH_1 : |c * k1 + (2 / 5 : ℝ) * uH| ≤ B :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hk0_u1_0 := hseg_u k0 0 hk0_u0_0 hk0_uH_0 u1 ⟨hu_ord, huH⟩
  have hk0_u1_1 := hseg_u k0 (2 / 5) hk0_u0_1 hk0_uH_1 u1 ⟨hu_ord, huH⟩
  have hk1_u1_0 := hseg_u k1 0 hk1_u0_0 hk1_uH_0 u1 ⟨hu_ord, huH⟩
  have hk1_u1_1 := hseg_u k1 (2 / 5) hk1_u0_1 hk1_uH_1 u1 ⟨hu_ord, huH⟩
  have hkL_in : kL ∈ Icc k0 k1 := ⟨hkL, hk_ord.trans hkH⟩
  have hkH_in : kH ∈ Icc k0 k1 := ⟨hkL.trans hk_ord, hkH⟩
  exact max_le
    (max_le
      (max_le (hseg_k u0 0 hk0_u0_0 hk1_u0_0 kL hkL_in)
        (hseg_k u0 (2 / 5) hk0_u0_1 hk1_u0_1 kL hkL_in))
      (max_le (hseg_k u1 0 hk0_u1_0 hk1_u1_0 kL hkL_in)
        (hseg_k u1 (2 / 5) hk0_u1_1 hk1_u1_1 kL hkL_in)))
    (max_le
      (max_le (hseg_k u0 0 hk0_u0_0 hk1_u0_0 kH hkH_in)
        (hseg_k u0 (2 / 5) hk0_u0_1 hk1_u0_1 kH hkH_in))
      (max_le (hseg_k u1 0 hk0_u1_0 hk1_u1_0 kH hkH_in)
        (hseg_k u1 (2 / 5) hk0_u1_1 hk1_u1_1 kH hkH_in)))

private theorem rawCapA1AndKBoundsDI_sound
    {rUrat : URat} {rlLo ruHi dLbLo kLoS kHiS : SInt} {bI gI a1Pt : DInterval}
    (hr_v : rUrat.valid = true) (hR_lo : (41 / 20 : ℝ) ≤ rUrat.toReal) (hru1 : 1 ≤ ruHi.toReal)
    (h : rawCapA1AndKBoundsDI (DInterval.ofURat rUrat) rlLo ruHi bI gI dLbLo = some (a1Pt, kLoS, kHiS)) :
    let R := rUrat.toReal
    let rl := rlLo.toReal
    let ru := ruHi.toReal
    let bl := bI.lo.toReal
    let bu := bI.hi.toReal
    let gl := gI.lo.toReal
    let gu := gI.hi.toReal
    let σ_hi := sigmaHi5To9I.lo.toReal
    a1Pt.mem a1Pt.lo.toReal ∧
      (max 0 ((3 / 2 : ℝ) * bu + (3 / 8 : ℝ) * ru ^ 2) *
          max 0 (min (ru + 1) (((3 + σ_hi) * ru - gl - dLbLo.toReal) / 3)) +
        (3 / 2 : ℝ) * jointProductUpper bl bu gl gu +
        (3 / 2 : ℝ) * (max 0 (R - rl) ^ 2 / 8) * (ru - gl) +
        (1 / 4 : ℝ) * ru ^ 3 - (1 / 2 : ℝ) * rl -
        (1 / 4 : ℝ) * (signedCellDefectLower rl ru bl bu gl gu) ^ 2 ≤ a1Pt.lo.toReal) ∧
      kLoS.toReal ≤ max (-3 * signedRhoBetaUpper rl ru bu - R * (R + 2 - (3 / 2 : ℝ) * rl) / (R + 1 / 2) * (ru - 1))
        (sidePriceReal ((1 + bu) / 2) ((rl + gl) / 2) - R * (ru - gl) / 2 - 3 * bu -
          (3 / 2 : ℝ) * jointProductUpper rl ru gl gu) ∧
      min (-3 * signedRhoBetaLower rl ru bl + R * (R + 2 - (3 / 2 : ℝ) * rl) / (R + 1 / 2) * (ru - 1))
        (R * (ru + gu) / 2 - sidePriceReal ((1 - bl) / 2) ((rl - gu) / 2) - 3 * bl +
          (3 / 2 : ℝ) * jointProductUpper rl ru (-gu) (-gl)) ≤ kHiS.toReal := by
  unfold rawCapA1AndKBoundsDI at h
  obtain ⟨hrph_pg, h⟩ := guard_cond_eq_some h
  simp only [forceHighDI_eq, forceHighSInt_eq, Option.some.injEq, Prod.mk.injEq] at h
  rcases h with ⟨ha1_eq, hkL_eq, hkH_eq⟩
  subst ha1_eq
  dsimp only
  set R := rUrat.toReal
  set rl := rlLo.toReal
  set ru := ruHi.toReal
  set bl := bI.lo.toReal
  set bu := bI.hi.toReal
  set gl := gI.lo.toReal
  set gu := gI.hi.toReal
  set σ_hi := sigmaHi5To9I.lo.toReal
  have hr_m := DInterval.mem_ofURat hr_v
  set rbLoS := SInt.min (DInterval.mul (ptDI rlLo) (ptDI bI.lo)).lo (DInterval.mul (ptDI ruHi) (ptDI bI.lo)).lo
  set rbHiS := SInt.max (DInterval.mul (ptDI rlLo) (ptDI bI.hi)).hi (DInterval.mul (ptDI ruHi) (ptDI bI.hi)).hi
  have hrbLo : rbLoS.toReal ≤ signedRhoBetaLower rl ru bl := by
    dsimp [rbLoS]; unfold signedRhoBetaLower; rw [SInt.toReal_min]
    exact min_le_min (DInterval.mem_mul (ptDI_mem_self rlLo) (ptDI_mem_self bI.lo)).1
      (DInterval.mem_mul (ptDI_mem_self ruHi) (ptDI_mem_self bI.lo)).1
  have hrbHi : signedRhoBetaUpper rl ru bu ≤ rbHiS.toReal := by
    dsimp [rbHiS]; unfold signedRhoBetaUpper; rw [SInt.toReal_max]
    exact max_le_max (DInterval.mem_mul (ptDI_mem_self rlLo) (ptDI_mem_self bI.hi)).2
      (DInterval.mem_mul (ptDI_mem_self ruHi) (ptDI_mem_self bI.hi)).2
  set distLo := SInt.maxZero (SInt.max (SInt.sub gI.lo rbHiS) (SInt.sub rbLoS gI.hi))
  have hdist_nn : 0 ≤ distLo.toReal := by dsimp [distLo]; rw [SInt.toReal_maxZero]; positivity
  have hdist_le : distLo.toReal ≤ signedCellDefectLower rl ru bl bu gl gu := by
    dsimp [distLo]; unfold signedCellDefectLower intervalAbsLower
    rw [SInt.toReal_maxZero, SInt.toReal_max, SInt.toReal_sub, SInt.toReal_sub]
    exact max_le_max le_rfl (max_le_max (by linarith [hrbHi]) (by linarith [hrbLo]))
  set gamPotHi := (DInterval.divNat (DInterval.sq (diMaxZero5To9 (DInterval.sub (DInterval.ofURat rUrat) (ptDI rlLo)))) 8).hi
  have hgamPot_le : max 0 (R - rl) ^ 2 / 8 ≤ gamPotHi.toReal :=
    (DInterval.mem_divNat (DInterval.mem_sq (mem_diMaxZero5To9 (DInterval.mem_sub hr_m (ptDI_mem_self rlLo)))) (by decide : 0 < 8)).2
  have hgamPot_nn : 0 ≤ max 0 (R - rl) ^ 2 / 8 := by positivity
  set prodBgHi := jointProdHi5To9DI bI.lo bI.hi gI.lo gI.hi
  have hprodBg_le : jointProductUpper bl bu gl gu ≤ prodBgHi.toReal := jointProdHi5To9DI_sound _ _ _ _
  have h1 : (DInterval.ofNat 1).mem (1 : ℝ) := by simpa using DInterval.mem_ofNat 1
  have h2 : (DInterval.ofNat 2).mem (2 : ℝ) := by simpa using DInterval.mem_ofNat 2
  have h3 : (DInterval.ofNat 3).mem (3 : ℝ) := by simpa using DInterval.mem_ofNat 3
  have hhalf : (DInterval.ofURat ⟨1, 2⟩).mem (1 / 2 : ℝ) := by
    simpa [URat.toReal] using DInterval.mem_ofURat (q := ⟨1, 2⟩) (by decide)
  have h3half : (DInterval.ofURat ⟨3, 2⟩).mem (3 / 2 : ℝ) := by
    simpa [URat.toReal] using DInterval.mem_ofURat (q := ⟨3, 2⟩) (by decide)
  have h38 : (DInterval.ofURat ⟨3, 8⟩).mem (3 / 8 : ℝ) := by
    simpa [URat.toReal] using DInterval.mem_ofURat (q := ⟨3, 8⟩) (by decide)
  have hsigHi_m : sigmaHi5To9I.mem σ_hi := by
    refine ⟨le_rfl, ?_⟩
    have hm := DInterval.mem_ofURat (q := ⟨31622776602, 10000000000⟩) (by decide)
    exact hm.1.trans hm.2
  set jDefHi := (DInterval.divNat
    (DInterval.sub (DInterval.sub (DInterval.mul (DInterval.add (DInterval.ofNat 3) sigmaHi5To9I) (ptDI ruHi))
      (ptDI gI.lo)) (ptDI dLbLo)) 3).hi
  have hjDef_le : ((3 + σ_hi) * ru - gl - dLbLo.toReal) / 3 ≤ jDefHi.toReal :=
    (DInterval.mem_divNat
      (DInterval.mem_sub (DInterval.mem_sub (DInterval.mem_mul (DInterval.mem_add h3 hsigHi_m) (ptDI_mem_self ruHi))
        (ptDI_mem_self gI.lo)) (ptDI_mem_self dLbLo)) (by decide : 0 < 3)).2
  set jHi := SInt.maxZero (SInt.min (DInterval.add (ptDI ruHi) (DInterval.ofNat 1)).hi jDefHi)
  have hjHi_le : max 0 (min (ru + 1) (((3 + σ_hi) * ru - gl - dLbLo.toReal) / 3)) ≤ jHi.toReal := by
    dsimp [jHi]; rw [SInt.toReal_maxZero, SInt.toReal_min]
    exact max_le_max le_rfl (min_le_min (DInterval.mem_add (ptDI_mem_self ruHi) h1).2 hjDef_le)
  set coefJHi := SInt.maxZero
    (DInterval.add (DInterval.mul (DInterval.ofURat ⟨3, 2⟩) (ptDI bI.hi))
      (DInterval.mul (DInterval.ofURat ⟨3, 8⟩) (DInterval.sq (ptDI ruHi)))).hi
  have hcoefJ_le : max 0 ((3 / 2 : ℝ) * bu + (3 / 8 : ℝ) * ru ^ 2) ≤ coefJHi.toReal := by
    dsimp [coefJHi]; rw [SInt.toReal_maxZero]
    exact max_le_max le_rfl (DInterval.mem_add
      (DInterval.mem_mul h3half (ptDI_mem_self bI.hi))
      (DInterval.mem_mul h38 (DInterval.mem_sq (ptDI_mem_self ruHi)))).2
  set a1Hi := SInt.sub (SInt.sub
    (SInt.add
      (SInt.add (DInterval.mul (ptDI coefJHi) (ptDI jHi)).hi
        (DInterval.mul (DInterval.ofURat ⟨3, 2⟩) (ptDI prodBgHi)).hi)
      (SInt.add
        (DInterval.mul (DInterval.mul (DInterval.ofURat ⟨3, 2⟩) (ptDI gamPotHi))
          (diMaxZero5To9 (DInterval.sub (ptDI ruHi) (ptDI gI.lo)))).hi
        (DInterval.divNat (DInterval.pow (ptDI ruHi) 3) 4).hi))
    (DInterval.divNat (ptDI rlLo) 2).lo)
    (DInterval.divNat (DInterval.sq (ptDI distLo)) 4).lo
  have ha1_le : max 0 ((3 / 2 : ℝ) * bu + (3 / 8 : ℝ) * ru ^ 2) *
      max 0 (min (ru + 1) (((3 + σ_hi) * ru - gl - dLbLo.toReal) / 3)) +
      (3 / 2 : ℝ) * jointProductUpper bl bu gl gu +
      (3 / 2 : ℝ) * (max 0 (R - rl) ^ 2 / 8) * (ru - gl) +
      (1 / 4 : ℝ) * ru ^ 3 - (1 / 2 : ℝ) * rl -
      (1 / 4 : ℝ) * (signedCellDefectLower rl ru bl bu gl gu) ^ 2 ≤
      (ptDI a1Hi).lo.toReal := by
    dsimp [a1Hi, ptDI]
    simp only [SInt.toReal_sub, SInt.toReal_add]
    have ht1 : max 0 ((3 / 2 : ℝ) * bu + (3 / 8 : ℝ) * ru ^ 2) *
        max 0 (min (ru + 1) (((3 + σ_hi) * ru - gl - dLbLo.toReal) / 3)) ≤
        (DInterval.mul (ptDI coefJHi) (ptDI jHi)).hi.toReal :=
      (mul_le_mul hcoefJ_le hjHi_le (le_max_left 0 _) ((le_max_left 0 _).trans hcoefJ_le)).trans
        (DInterval.mem_mul (ptDI_mem_self coefJHi) (ptDI_mem_self jHi)).2
    have ht2 : (3 / 2 : ℝ) * jointProductUpper bl bu gl gu ≤
        (DInterval.mul (DInterval.ofURat ⟨3, 2⟩) (ptDI prodBgHi)).hi.toReal :=
      (mul_le_mul_of_nonneg_left hprodBg_le (by positivity)).trans
        (DInterval.mem_mul h3half (ptDI_mem_self prodBgHi)).2
    have ht3 : (3 / 2 : ℝ) * (max 0 (R - rl) ^ 2 / 8) * (ru - gl) ≤
        (DInterval.mul (DInterval.mul (DInterval.ofURat ⟨3, 2⟩) (ptDI gamPotHi))
          (diMaxZero5To9 (DInterval.sub (ptDI ruHi) (ptDI gI.lo)))).hi.toReal := by
      have hm := (DInterval.mem_mul (DInterval.mem_mul h3half (ptDI_mem_self gamPotHi))
        (mem_diMaxZero5To9 (DInterval.mem_sub (ptDI_mem_self ruHi) (ptDI_mem_self gI.lo)))).2
      have hrug : ru - gl ≤ max 0 (ru - gl) := le_max_right 0 _
      have h12 : (3 / 2 : ℝ) * (max 0 (R - rl) ^ 2 / 8) * (ru - gl) ≤
          (3 / 2 : ℝ) * gamPotHi.toReal * max 0 (ru - gl) := by
        calc
          (3 / 2 : ℝ) * (max 0 (R - rl) ^ 2 / 8) * (ru - gl)
            ≤ (3 / 2 : ℝ) * (max 0 (R - rl) ^ 2 / 8) * max 0 (ru - gl) :=
              mul_le_mul_of_nonneg_left hrug (by positivity)
          _ ≤ (3 / 2 : ℝ) * gamPotHi.toReal * max 0 (ru - gl) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgamPot_le (by positivity)) (le_max_left 0 _)
      exact h12.trans hm
    have ht4 := (DInterval.mem_divNat (DInterval.mem_pow (ptDI_mem_self ruHi) 3) (by decide : 0 < 4)).2
    have ht5 := (DInterval.mem_divNat (ptDI_mem_self rlLo) (by decide : 0 < 2)).1
    have ht6 : (DInterval.divNat (DInterval.sq (ptDI distLo)) 4).lo.toReal ≤
        (1 / 4 : ℝ) * (signedCellDefectLower rl ru bl bu gl gu) ^ 2 := by
      have hm := (DInterval.mem_divNat (DInterval.mem_sq (ptDI_mem_self distLo)) (by decide : 0 < 4)).1
      have hsq : distLo.toReal ^ 2 ≤ (signedCellDefectLower rl ru bl bu gl gu) ^ 2 := by
        nlinarith [hdist_nn, hdist_le]
      push_cast at hm
      linarith [hm, hsq]
    push_cast at ht4 ht5
    dsimp only [ru, rl, ptDI] at ht1 ht2 ht3 ht4 ht5 ht6 ⊢
    linarith [ht1, ht2, ht3, ht4, ht5, ht6]
  set cRadHi := (DInterval.mul
    (DInterval.divPos (diMaxZero5To9 (DInterval.mul (DInterval.ofURat rUrat)
      (DInterval.sub (DInterval.add (DInterval.ofURat rUrat) (DInterval.ofNat 2))
        (DInterval.mul (DInterval.ofURat ⟨3, 2⟩) (ptDI rlLo)))))
      (DInterval.add (DInterval.ofURat rUrat) (DInterval.ofURat ⟨1, 2⟩)))
    (diMaxZero5To9 (DInterval.sub (ptDI ruHi) (DInterval.ofNat 1)))).hi
  have hcRad_le : R * (R + 2 - (3 / 2 : ℝ) * rl) / (R + 1 / 2) * (ru - 1) ≤ cRadHi.toReal := by
    have hm := (DInterval.mem_mul
      (DInterval.mem_divPos hrph_pg
        (mem_diMaxZero5To9 (DInterval.mem_mul hr_m
          (DInterval.mem_sub (DInterval.mem_add hr_m h2)
            (DInterval.mem_mul h3half (ptDI_mem_self rlLo)))))
        (DInterval.mem_add hr_m hhalf))
      (mem_diMaxZero5To9 (DInterval.mem_sub (ptDI_mem_self ruHi) h1))).2
    have hru1_nn : 0 ≤ ru - 1 := by linarith [hru1]
    have hru1_eq : max 0 (ru - 1) = ru - 1 := max_eq_right hru1_nn
    rw [hru1_eq] at hm
    have hnum_le : R * (R + 2 - (3 / 2 : ℝ) * rl) ≤ max 0 (R * (R + 2 - (3 / 2 : ℝ) * rl)) :=
      le_max_right 0 _
    exact (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hnum_le (by linarith [hR_lo])) hru1_nn).trans hm
  refine ⟨ptDI_mem_self _, ha1_le, ?_, ?_⟩
  · rw [← hkL_eq, SInt.toReal_max]
    refine max_le_max ?_ ?_
    · rw [SInt.toReal_sub]
      have hm := (DInterval.mem_mulNat 3 (ptDI_mem_self (SInt.negate rbHiS))).1
      rw [SInt.toReal_negate] at hm
      have hm' : (DInterval.mulNat 3 (ptDI (SInt.negate rbHiS))).lo.toReal ≤ -3 * rbHiS.toReal := by
        simpa using hm
      linarith [hm', hrbHi, hcRad_le]
    · simp only [SInt.toReal_sub]
      have hsp := sidePriceLo5To9DI_sound
        (DInterval.mem_divNat (DInterval.mem_add h1 (ptDI_mem_self bI.hi)) (by decide : 0 < 2))
        (DInterval.mem_divNat (DInterval.mem_add (ptDI_mem_self rlLo) (ptDI_mem_self gI.lo)) (by decide : 0 < 2))
      have hrd : R * (ru - gl) / 2 ≤
          (DInterval.divNat (DInterval.mul (DInterval.ofURat rUrat)
            (diMaxZero5To9 (DInterval.sub (ptDI ruHi) (ptDI gI.lo)))) 2).hi.toReal := by
        have hm := (DInterval.mem_divNat (DInterval.mem_mul hr_m
          (mem_diMaxZero5To9 (DInterval.mem_sub (ptDI_mem_self ruHi) (ptDI_mem_self gI.lo)))) (by decide : 0 < 2)).2
        have h1m : R * (ru - gl) ≤ R * max 0 (ru - gl) :=
          mul_le_mul_of_nonneg_left (le_max_right 0 _) (by linarith [hR_lo])
        exact (div_le_div_of_nonneg_right h1m (by positivity)).trans hm
      have h3bu : 3 * bu ≤ (DInterval.mulNat 3 (ptDI bI.hi)).hi.toReal := by
        simpa using (DInterval.mem_mulNat 3 (ptDI_mem_self bI.hi)).2
      have hjp : (3 / 2 : ℝ) * jointProductUpper rl ru gl gu ≤
          (DInterval.mul (DInterval.ofURat ⟨3, 2⟩) (ptDI (jointProdHi5To9DI rlLo ruHi gI.lo gI.hi))).hi.toReal :=
        (mul_le_mul_of_nonneg_left (jointProdHi5To9DI_sound _ _ _ _) (by positivity)).trans
          (DInterval.mem_mul h3half (ptDI_mem_self _)).2
      linarith [hsp, hrd, h3bu, hjp]
  · rw [← hkH_eq, SInt.toReal_min]
    refine min_le_min ?_ ?_
    · rw [SInt.toReal_add]
      have hm := (DInterval.mem_mulNat 3 (ptDI_mem_self (SInt.negate rbLoS))).2
      rw [SInt.toReal_negate] at hm
      have hm' : -3 * rbLoS.toReal ≤ (DInterval.mulNat 3 (ptDI (SInt.negate rbLoS))).hi.toReal := by
        simpa using hm
      linarith [hm', hrbLo, hcRad_le]
    · simp only [SInt.toReal_add, SInt.toReal_sub]
      have hsp := sidePriceLo5To9DI_sound
        (DInterval.mem_divNat (DInterval.mem_sub h1 (ptDI_mem_self bI.lo)) (by decide : 0 < 2))
        (DInterval.mem_divNat (DInterval.mem_sub (ptDI_mem_self rlLo) (ptDI_mem_self gI.hi)) (by decide : 0 < 2))
      have hrd : R * (ru + gu) / 2 ≤
          (DInterval.divNat (DInterval.mul (DInterval.ofURat rUrat)
            (diMaxZero5To9 (DInterval.add (ptDI ruHi) (ptDI gI.hi)))) 2).hi.toReal := by
        have hm := (DInterval.mem_divNat (DInterval.mem_mul hr_m
          (mem_diMaxZero5To9 (DInterval.mem_add (ptDI_mem_self ruHi) (ptDI_mem_self gI.hi)))) (by decide : 0 < 2)).2
        have h1m : R * (ru + gu) ≤ R * max 0 (ru + gu) :=
          mul_le_mul_of_nonneg_left (le_max_right 0 _) (by linarith [hR_lo])
        exact (div_le_div_of_nonneg_right h1m (by positivity)).trans hm
      have h3bl : (DInterval.mulNat 3 (ptDI bI.lo)).lo.toReal ≤ 3 * bl := by
        simpa using (DInterval.mem_mulNat 3 (ptDI_mem_self bI.lo)).1
      have hjp : (3 / 2 : ℝ) * jointProductUpper rl ru (-gu) (-gl) ≤
          (DInterval.mul (DInterval.ofURat ⟨3, 2⟩)
            (ptDI (jointProdHi5To9DI rlLo ruHi (SInt.negate gI.hi) (SInt.negate gI.lo)))).hi.toReal := by
        have hjs := jointProdHi5To9DI_sound rlLo ruHi (SInt.negate gI.hi) (SInt.negate gI.lo)
        rw [SInt.toReal_negate, SInt.toReal_negate] at hjs
        exact (mul_le_mul_of_nonneg_left hjs (by positivity)).trans
          (DInterval.mem_mul h3half (ptDI_mem_self _)).2
      linarith [hsp, hrd, h3bl, hjp]

private theorem rawCapEvalOneCDI_sound
    {n : Nat} {cU : URat} {a1Pt : DInterval}
    {rlLo ruHi gLo kfHi sfHi kLoS kHiS vHi netS : SInt}
    {A₁_box M kLo_box kHi_box : ℝ}
    (hc_v : cU.valid = true) (hc_pos : 0 < cU.toReal)
    (ha1_m : a1Pt.mem a1Pt.lo.toReal) (ha1_le : A₁_box ≤ a1Pt.lo.toReal)
    (hkLo_le : kLoS.toReal ≤ kLo_box) (hk_ord : kLo_box ≤ kHi_box) (hkHi_le : kHi_box ≤ kHiS.toReal)
    (hM1 : 1 ≤ M) (hvHi_le : 2 * M / 3 - 1 / 2 ≤ vHi.toReal)
    (hsf_nn : 0 ≤ sfHi.toReal)
    (hev : rawCapEvalOneCDI n (DInterval.ofURat cU) a1Pt rlLo ruHi gLo kfHi sfHi kLoS kHiS vHi = some netS) :
    0 < signedCellCurvature gLo.toReal cU.toReal rlLo.toReal ∧
      fiveToNineCornerCap A₁_box M kLo_box kHi_box gLo.toReal kfHi.toReal sfHi.toReal cU.toReal rlLo.toReal <
        (n : ℝ) * cU.toReal * rlLo.toReal ∧
      fiveToNineCornerCap A₁_box M kLo_box kHi_box gLo.toReal kfHi.toReal sfHi.toReal cU.toReal ruHi.toReal <
        (n : ℝ) * cU.toReal * ruHi.toReal ∧
      fiveToNineCornerCap A₁_box M kLo_box kHi_box gLo.toReal kfHi.toReal sfHi.toReal cU.toReal rlLo.toReal -
        (n : ℝ) * (cU.toReal - ceHi5To9I.lo.toReal) * rlLo.toReal ≤ netS.toReal ∧
      fiveToNineCornerCap A₁_box M kLo_box kHi_box gLo.toReal kfHi.toReal sfHi.toReal cU.toReal ruHi.toReal -
        (n : ℝ) * (cU.toReal - ceHi5To9I.lo.toReal) * ruHi.toReal ≤ netS.toReal := by
  unfold rawCapEvalOneCDI at hev
  obtain ⟨net1, hnet1, hev⟩ := Option.bind_eq_some_iff.mp hev
  obtain ⟨net2, hnet2, hev⟩ := Option.bind_eq_some_iff.mp hev
  injection hev with hev_eq
  subst hev_eq
  have hc_m := DInterval.mem_ofURat hc_v
  have hhalf : (DInterval.ofURat ⟨1, 2⟩).mem (1 / 2 : ℝ) := by
    simpa [URat.toReal] using DInterval.mem_ofURat (q := ⟨1, 2⟩) (by decide)
  have hpsi0_m : DInterval.zero.mem (0 : ℝ) := by
    unfold DInterval.zero DInterval.mem; simp [SInt.toReal_zero]
  have hpsi1_m : (DInterval.ofURat ⟨2, 5⟩).mem (2 / 5 : ℝ) := by
    simpa [URat.toReal] using DInterval.mem_ofURat (q := ⟨2, 5⟩) (by decide)
  have huv0_m : (DInterval.neg (DInterval.ofURat ⟨1, 2⟩)).mem (-1 / 2 : ℝ) := by
    simpa [neg_div] using DInterval.mem_neg hhalf
  set bLinHi := SInt.max
    (SInt.max (SInt.max (SInt.max SInt.zero
      (diAbs5To9 (DInterval.add (DInterval.mul (DInterval.ofURat cU) (ptDI kLoS))
        (DInterval.mul DInterval.zero (DInterval.neg (DInterval.ofURat ⟨1, 2⟩))))).hi)
      (diAbs5To9 (DInterval.add (DInterval.mul (DInterval.ofURat cU) (ptDI kLoS))
        (DInterval.mul (DInterval.ofURat ⟨2, 5⟩) (DInterval.neg (DInterval.ofURat ⟨1, 2⟩))))).hi)
      (SInt.max
        (diAbs5To9 (DInterval.add (DInterval.mul (DInterval.ofURat cU) (ptDI kLoS))
          (DInterval.mul DInterval.zero (ptDI vHi)))).hi
        (diAbs5To9 (DInterval.add (DInterval.mul (DInterval.ofURat cU) (ptDI kLoS))
          (DInterval.mul (DInterval.ofURat ⟨2, 5⟩) (ptDI vHi)))).hi))
    (SInt.max (SInt.max
      (diAbs5To9 (DInterval.add (DInterval.mul (DInterval.ofURat cU) (ptDI kHiS))
        (DInterval.mul DInterval.zero (DInterval.neg (DInterval.ofURat ⟨1, 2⟩))))).hi
      (diAbs5To9 (DInterval.add (DInterval.mul (DInterval.ofURat cU) (ptDI kHiS))
        (DInterval.mul (DInterval.ofURat ⟨2, 5⟩) (DInterval.neg (DInterval.ofURat ⟨1, 2⟩))))).hi)
      (SInt.max
        (diAbs5To9 (DInterval.add (DInterval.mul (DInterval.ofURat cU) (ptDI kHiS))
          (DInterval.mul DInterval.zero (ptDI vHi)))).hi
        (diAbs5To9 (DInterval.add (DInterval.mul (DInterval.ofURat cU) (ptDI kHiS))
          (DInterval.mul (DInterval.ofURat ⟨2, 5⟩) (ptDI vHi)))).hi))
  have hbLin_le : fourCornerB kLo_box kHi_box (-1 / 2) (2 * M / 3 - 1 / 2) 0 cU.toReal ≤ bLinHi.toReal := by
    refine (fourCornerB_mono_box hkLo_le hk_ord hkHi_le (by linarith [hM1]) hvHi_le).trans ?_
    unfold fourCornerB
    dsimp only [bLinHi]
    simp only [SInt.toReal_max, SInt.toReal_zero]
    have hab : ∀ {kS : SInt} {uvI psiI : DInterval} {uv psi : ℝ},
        uvI.mem uv → psiI.mem psi →
        |cU.toReal * kS.toReal + psi * uv| ≤
          (diAbs5To9 (DInterval.add (DInterval.mul (DInterval.ofURat cU) (ptDI kS))
            (DInterval.mul psiI uvI))).hi.toReal := fun huv hpsi =>
      (mem_diAbs5To9 (DInterval.mem_add (DInterval.mem_mul hc_m (ptDI_mem_self _))
        (DInterval.mem_mul hpsi huv))).2
    exact max_le_max
      (max_le_max
        (max_le_max ((hab huv0_m hpsi0_m).trans (le_max_right 0 _)) (hab huv0_m hpsi1_m))
        (max_le_max (hab (ptDI_mem_self vHi) hpsi0_m) (hab (ptDI_mem_self vHi) hpsi1_m)))
      (max_le_max
        (max_le_max (hab huv0_m hpsi0_m) (hab huv0_m hpsi1_m))
        (max_le_max (hab (ptDI_mem_self vHi) hpsi0_m) (hab (ptDI_mem_self vHi) hpsi1_m)))
  have hb_nn : 0 ≤ fourCornerB kLo_box kHi_box (-1 / 2) (2 * M / 3 - 1 / 2) 0 cU.toReal := by
    unfold fourCornerB
    exact (abs_nonneg _).trans (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _))
  set numSq := DInterval.sq (DInterval.add (ptDI bLinHi) (ptDI sfHi))
  have hnumSq_le : (fourCornerB kLo_box kHi_box (-1 / 2) (2 * M / 3 - 1 / 2) 0 cU.toReal + sfHi.toReal) ^ 2 ≤
      numSq.hi.toReal := by
    have hm := (DInterval.mem_sq (DInterval.mem_add (ptDI_mem_self bLinHi) (ptDI_mem_self sfHi))).2
    have hsum_nn : 0 ≤ fourCornerB kLo_box kHi_box (-1 / 2) (2 * M / 3 - 1 / 2) 0 cU.toReal + sfHi.toReal :=
      add_nonneg hb_nn hsf_nn
    exact (by nlinarith [hbLin_le, hsum_nn] : _ ^ 2 ≤ (bLinHi.toReal + sfHi.toReal) ^ 2).trans hm
  have h15_m : (DInterval.ofURat ⟨1, 5⟩).mem (1 / 5 : ℝ) := by
    simpa [URat.toReal] using DInterval.mem_ofURat (q := ⟨1, 5⟩) (by decide)
  have hglNeg_m : (ptDI (SInt.min SInt.zero gLo)).mem (min 0 gLo.toReal) := by
    have hm := ptDI_mem_self (SInt.min SInt.zero gLo)
    rwa [SInt.toReal_min, SInt.toReal_zero] at hm
  have hce_m : ceHi5To9I.mem ceHi5To9I.lo.toReal := by
    refine ⟨le_rfl, ?_⟩
    have hm := DInterval.mem_ofURat (q := ⟨4097322, 10000000⟩) (by decide)
    exact hm.1.trans hm.2
  have hevalR : ∀ (rS : SInt) (netR : SInt),
      (let rPt := ptDI rS
       let qCurv := DInterval.add (DInterval.mul (DInterval.ofURat cU) rPt)
         (DInterval.mul (DInterval.ofURat ⟨1, 5⟩) (ptDI (SInt.min SInt.zero gLo)))
       let fourQ := DInterval.mulNat 4 qCurv
       cond (qCurv.posGuard && fourQ.posGuard)
         (let sqCap := DInterval.add (DInterval.add (ptDI kfHi) (DInterval.mul (DInterval.ofURat cU) a1Pt))
            (DInterval.divPos numSq fourQ)
          let rhsLic := DInterval.mulNat n (DInterval.mul (DInterval.ofURat cU) rPt)
          cond (SInt.blt sqCap.hi rhsLic.lo)
            (some (DInterval.sub sqCap (DInterval.mulNat n (DInterval.mul
              (DInterval.sub (DInterval.ofURat cU) ceHi5To9I) rPt))).hi)
            none)
         none) = some netR →
      0 < signedCellCurvature gLo.toReal cU.toReal rS.toReal ∧
      fiveToNineCornerCap A₁_box M kLo_box kHi_box gLo.toReal kfHi.toReal sfHi.toReal cU.toReal rS.toReal <
        (n : ℝ) * cU.toReal * rS.toReal ∧
      fiveToNineCornerCap A₁_box M kLo_box kHi_box gLo.toReal kfHi.toReal sfHi.toReal cU.toReal rS.toReal -
        (n : ℝ) * (cU.toReal - ceHi5To9I.lo.toReal) * rS.toReal ≤ netR.toReal := by
    intro rS netR hr_eq
    dsimp only at hr_eq
    obtain ⟨hqg, hr_eq⟩ := guard_cond_eq_some hr_eq
    obtain ⟨hlic_b, hr_eq⟩ := guard_cond_eq_some hr_eq
    injection hr_eq with hr_eq
    subst hr_eq
    simp only [Bool.and_eq_true] at hqg
    rcases hqg with ⟨hq_pg, h4q_pg⟩
    set qI := DInterval.add (DInterval.mul (DInterval.ofURat cU) (ptDI rS))
      (DInterval.mul (DInterval.ofURat ⟨1, 5⟩) (ptDI (SInt.min SInt.zero gLo)))
    have hq_m : qI.mem (signedCellCurvature gLo.toReal cU.toReal rS.toReal) := by
      unfold signedCellCurvature
      simpa [qI, div_eq_inv_mul] using DInterval.mem_add
        (DInterval.mem_mul hc_m (ptDI_mem_self rS))
        (DInterval.mem_mul h15_m hglNeg_m)
    have hQ_pos : 0 < signedCellCurvature gLo.toReal cU.toReal rS.toReal :=
      ((DInterval.posGuard_iff qI).mp hq_pg).trans_le hq_m.1
    have h4q_m : (DInterval.mulNat 4 qI).mem (4 * signedCellCurvature gLo.toReal cU.toReal rS.toReal) := by
      simpa using DInterval.mem_mulNat 4 hq_m
    have hnumSq_m : numSq.mem numSq.hi.toReal := by
      dsimp [numSq]
      have hs := DInterval.mem_sq (DInterval.mem_add (ptDI_mem_self bLinHi) (ptDI_mem_self sfHi))
      exact ⟨hs.1.trans hs.2, le_rfl⟩
    have hcap_le :
        fiveToNineCornerCap A₁_box M kLo_box kHi_box gLo.toReal kfHi.toReal sfHi.toReal cU.toReal rS.toReal ≤
        (DInterval.add (DInterval.add (ptDI kfHi) (DInterval.mul (DInterval.ofURat cU) a1Pt))
          (DInterval.divPos numSq (DInterval.mulNat 4 qI))).hi.toReal := by
      unfold fiveToNineCornerCap
      have hdiv_le :
          (fourCornerB kLo_box kHi_box (-1 / 2) (2 * M / 3 - 1 / 2) 0 cU.toReal + sfHi.toReal) ^ 2 /
            (4 * signedCellCurvature gLo.toReal cU.toReal rS.toReal) ≤
          numSq.hi.toReal / (4 * signedCellCurvature gLo.toReal cU.toReal rS.toReal) :=
        div_le_div_of_nonneg_right hnumSq_le (by linarith [hQ_pos])
      have hadd_m := (DInterval.mem_add (DInterval.mem_add (ptDI_mem_self kfHi)
        (DInterval.mem_mul hc_m ha1_m))
        (DInterval.mem_divPos h4q_pg hnumSq_m h4q_m)).2
      have hcA : cU.toReal * A₁_box ≤ cU.toReal * a1Pt.lo.toReal :=
        mul_le_mul_of_nonneg_left ha1_le hc_pos.le
      linarith [hcA, hdiv_le, hadd_m]
    have hrhs_m : (DInterval.mulNat n (DInterval.mul (DInterval.ofURat cU) (ptDI rS))).mem
        ((n : ℝ) * (cU.toReal * rS.toReal)) :=
      DInterval.mem_mulNat n (DInterval.mem_mul hc_m (ptDI_mem_self rS))
    have hlic_lt : fiveToNineCornerCap A₁_box M kLo_box kHi_box gLo.toReal kfHi.toReal sfHi.toReal cU.toReal rS.toReal <
        (n : ℝ) * cU.toReal * rS.toReal := by
      have := hcap_le.trans_lt (((SInt.blt_iff _ _).mp hlic_b).trans_le hrhs_m.1)
      linarith
    have hshift_m : (DInterval.mulNat n (DInterval.mul (DInterval.sub (DInterval.ofURat cU) ceHi5To9I)
        (ptDI rS))).mem ((n : ℝ) * ((cU.toReal - ceHi5To9I.lo.toReal) * rS.toReal)) :=
      DInterval.mem_mulNat n (DInterval.mem_mul (DInterval.mem_sub hc_m hce_m) (ptDI_mem_self rS))
    have hnet_hi :
        fiveToNineCornerCap A₁_box M kLo_box kHi_box gLo.toReal kfHi.toReal sfHi.toReal cU.toReal rS.toReal -
          (n : ℝ) * (cU.toReal - ceHi5To9I.lo.toReal) * rS.toReal ≤
        (DInterval.sub
          (DInterval.add (DInterval.add (ptDI kfHi) (DInterval.mul (DInterval.ofURat cU) a1Pt))
            (DInterval.divPos numSq (DInterval.mulNat 4 qI)))
          (DInterval.mulNat n (DInterval.mul (DInterval.sub (DInterval.ofURat cU) ceHi5To9I) (ptDI rS)))).hi.toReal := by
      set sqCapI := DInterval.add (DInterval.add (ptDI kfHi) (DInterval.mul (DInterval.ofURat cU) a1Pt))
        (DInterval.divPos numSq (DInterval.mulNat 4 qI))
      set shiftI := DInterval.mulNat n (DInterval.mul (DInterval.sub (DInterval.ofURat cU) ceHi5To9I) (ptDI rS))
      have hsub : sqCapI.hi.toReal - ((n : ℝ) * ((cU.toReal - ceHi5To9I.lo.toReal) * rS.toReal)) ≤
          (DInterval.sub sqCapI shiftI).hi.toReal := by
        unfold DInterval.sub DInterval.add DInterval.neg
        rw [SInt.toReal_add, SInt.toReal_negate]
        linarith [hshift_m.1]
      linarith [hcap_le, hsub]
    exact ⟨hQ_pos, hlic_lt, hnet_hi⟩
  obtain ⟨hQ1, hlic1, hnet1_s⟩ := hevalR rlLo net1 hnet1
  obtain ⟨_, hlic2, hnet2_s⟩ := hevalR ruHi net2 hnet2
  rw [SInt.toReal_max]
  exact ⟨hQ1, hlic1, hlic2, hnet1_s.trans (le_max_left _ _), hnet2_s.trans (le_max_right _ _)⟩

theorem rawCapBoxWithJ5To9DI_sound {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : Nat} {H : ℝ} {rlLo ruHi kfHi sfHi m4Hi dLbLo out : SInt} {bI gI : DInterval} {rUrat : URat}
    (h : rawCapBoxWithJ5To9DI n rlLo ruHi bI gI rUrat kfHi sfHi m4Hi dLbLo = some out)
    (hmax : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n)
    (hsupp : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ rUrat.toReal)
    (hR_lo : (41 / 20 : ℝ) ≤ rUrat.toReal)
    (hrl_pos : 0 < rlLo.toReal)
    (hr : thirdAbsoluteMoment P ∈ Icc rlLo.toReal ruHi.toReal)
    (hru : ruHi.toReal ≤ 37 / 20)
    (hb : bI.mem (signedSecondMoment P))
    (hg : gI.mem (thirdSignedMoment P))
    (hD_lb : dLbLo.toReal ≤ supportGapDefect P)
    (hsf_nn : 0 ≤ sfHi.toReal)
    (hm4_le : compensatedRadialM4 rUrat.toReal ruHi.toReal ≤ m4Hi.toReal)
    (hE : |fourierRemainderE P n H| ≤ kfHi.toReal + sfHi.toReal * |H|)
    (hc : optimalConstant n ∈ Icc (4097 / 10000 : ℝ) (501 / 1000)) :
    supportGapDefect P ≤ out.toReal := by
  unfold rawCapBoxWithJ5To9DI at h
  obtain ⟨hg_top, h⟩ := guard_cond_eq_some h
  obtain ⟨⟨a1Pt, kLoS, kHiS⟩, ha1k_eq, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨n1, hn1_eq, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨n2, hn2_eq, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨hphi_pg, h⟩ := guard_cond_eq_some h
  simp only [forceHighSInt_eq, Option.some.injEq] at h
  subst h
  simp only [Bool.and_eq_true] at hg_top
  rcases hg_top with ⟨hr_v, hn1_b⟩
  have hn_pos : 0 < n := Nat.le_of_ble_eq_true hn1_b
  set R := rUrat.toReal
  set rl := rlLo.toReal
  set ru := ruHi.toReal
  set bl := bI.lo.toReal
  set bu := bI.hi.toReal
  set gl := gI.lo.toReal
  set gu := gI.hi.toReal
  set σ_hi := sigmaHi5To9I.lo.toReal
  have hru1 : 1 ≤ ru := hP.one_le_thirdAbsoluteMoment.trans hr.2
  obtain ⟨ha1_m, ha1_le, hkLo_le, hkHi_le⟩ :=
    rawCapA1AndKBoundsDI_sound hr_v hR_lo hru1 ha1k_eq
  -- Prove `kLo_box ≤ k1Moment P ≤ kHi_box` (matching `FiveToNineDefectAndFourier.lean:2081–2114`):
  have hk_ord : max (-3 * signedRhoBetaUpper rl ru bu - R * (R + 2 - (3 / 2 : ℝ) * rl) / (R + 1 / 2) * (ru - 1))
      (sidePriceReal ((1 + bu) / 2) ((rl + gl) / 2) - R * (ru - gl) / 2 - 3 * bu -
        (3 / 2 : ℝ) * jointProductUpper rl ru gl gu) ≤
      min (-3 * signedRhoBetaLower rl ru bl + R * (R + 2 - (3 / 2 : ℝ) * rl) / (R + 1 / 2) * (ru - 1))
        (R * (ru + gu) / 2 - sidePriceReal ((1 - bl) / 2) ((rl - gu) / 2) - 3 * bl +
          (3 / 2 : ℝ) * jointProductUpper rl ru (-gu) (-gl)) := by
    have hR0 : 0 ≤ R := by linarith [hR_lo]
    have h4 := integrable_fourth_of_ae_abs_le hsupp
    have hp_up := (hP.pos_hankel_bounds (hsupp.mono fun x hx _ => (le_abs_self x).trans hx)).2.1.2.2.2.1
    have hm_up := (hP.neg_hankel_bounds (hsupp.mono fun x hx _ => (neg_le_abs x).trans hx)).2.1.2.2.2.1
    have hlow_side : ∀ {s : Set ℝ} {ah b_lo : ℝ},
        0 < ah → (∫ x in s, x ^ 2 ∂(P : Measure ℝ)) ≤ ah →
        0 ≤ (∫ x in s, |x| ^ 3 ∂(P : Measure ℝ)) →
        b_lo ≤ (∫ x in s, |x| ^ 3 ∂(P : Measure ℝ)) →
        max 0 b_lo ^ 2 / ah ≤ ∫ x in s, x ^ 4 ∂(P : Measure ℝ) := by
      intro s ah b_lo hah ha hb0 hb'
      set t := max 0 b_lo / ah
      have ht0 : 0 ≤ t := div_nonneg (le_max_left 0 b_lo) hah.le
      have hh : (fun x : ℝ => x ^ 2 * (|x| - t) ^ 2) =
          fun x : ℝ => x ^ 4 - 2 * t * |x| ^ 3 + t ^ 2 * x ^ 2 := by
        funext x
        rw [show |x| ^ 3 = |x| ^ 2 * |x| by ring, sq_abs]
        nlinarith only [sq_abs x, show x ^ 2 * |x| ^ 2 = x ^ 4 by rw [sq_abs]; ring]
      have hnn := integral_nonneg (μ := (P : Measure ℝ).restrict s)
        (fun x : ℝ => mul_nonneg (sq_nonneg x) (sq_nonneg (|x| - t)))
      have hi1 : Integrable (fun x : ℝ => x ^ 4 - 2 * t * |x| ^ 3) ((P : Measure ℝ).restrict s) :=
        h4.restrict.sub (hP.integrable_abs_cube.restrict.const_mul (2 * t))
      rw [hh, integral_add hi1 (hP.integrable_sq.restrict.const_mul (t ^ 2)),
        integral_sub h4.restrict (hP.integrable_abs_cube.restrict.const_mul (2 * t)),
        integral_const_mul, integral_const_mul] at hnn
      have hu := mul_le_mul_of_nonneg_left (max_le hb0 hb') (by positivity : 0 ≤ 2 * t)
      have hA' := mul_le_mul_of_nonneg_left ha (sq_nonneg t)
      have hid : max 0 b_lo ^ 2 / ah = 2 * t * max 0 b_lo - t ^ 2 * ah := by
        dsimp [t]; field_simp [hah.ne']; ring
      linarith
    have hs0 : sidePriceReal ((1 + bu) / 2) ((rl + gl) / 2) ≤ posFourthMoment P := by
      unfold sidePriceReal
      split_ifs with hpos
      · exact hlow_side (s := Ioi 0) hpos
          (by change posSecondMoment P ≤ (1 + bu) / 2; rw [posSecondMoment_eq hP]; linarith [hb.2])
          hP.pos_and_neg_thirdMoment_pos.1.le
          (by change (rl + gl) / 2 ≤ posThirdMoment P; rw [posThirdMoment_eq hP]; linarith [hr.1, hg.1])
      · exact integral_nonneg fun _ => by positivity
    have hs1 : posFourthMoment P ≤ R * (ru + gu) / 2 := by
      rw [posThirdMoment_eq hP] at hp_up
      linarith [hp_up, mul_le_mul_of_nonneg_left (add_le_add hr.2 hg.2) hR0]
    have hs2 : sidePriceReal ((1 - bl) / 2) ((rl - gu) / 2) ≤ negFourthMoment P := by
      unfold sidePriceReal
      split_ifs with hpos
      · exact hlow_side (s := Iio 0) hpos
          (by change negSecondMoment P ≤ (1 - bl) / 2; rw [negSecondMoment_eq hP]; linarith [hb.1])
          hP.pos_and_neg_thirdMoment_pos.2.le
          (by change (rl - gu) / 2 ≤ negThirdMoment P; rw [negThirdMoment_eq hP]; linarith [hr.1, hg.2])
      · exact integral_nonneg fun _ => by positivity
    have hs3 : negFourthMoment P ≤ R * (ru - gl) / 2 := by
      rw [negThirdMoment_eq hP] at hm_up
      linarith [hm_up, mul_le_mul_of_nonneg_left (sub_le_sub hr.2 hg.1) hR0]
    obtain ⟨hk0_rad, hk1_rad⟩ := hP.k1Moment_mem_Icc_of_support_signed_cell hsupp
      hR_lo hrl_pos.le hr.1 hr.2 hru hb.1 hb.2
    have hC_ge : supportK1Radius R ru ≤ R * (R + 2 - (3 / 2 : ℝ) * rl) / (R + 1 / 2) * (ru - 1) := by
      unfold supportK1Radius
      refine mul_le_mul_of_nonneg_right ?_ (by linarith [hru1])
      refine div_le_div_of_nonneg_right ?_ (by linarith [hR0])
      exact mul_le_mul_of_nonneg_left (by linarith [hr.1, hr.2]) hR0
    have hup_rg := mul_le_jointProductUpper hr.1 hr.2 hg.1 hg.2
    have hlow_rg := mul_le_jointProductUpper hr.1 hr.2 (neg_le_neg hg.2) (neg_le_neg hg.1)
    have h4_eq := Floor42Moment.signedFourth_eq_difference h4
    have hk_id : k1Moment P = posFourthMoment P - negFourthMoment P - 3 * signedSecondMoment P -
        (3 / 2 : ℝ) * (thirdAbsoluteMoment P * thirdSignedMoment P) := by
      unfold k1Moment k1FromMoments; rw [h4_eq]; ring
    have hneg_prod : -(thirdAbsoluteMoment P * thirdSignedMoment P) ≤ jointProductUpper rl ru (-gu) (-gl) := by
      simpa only [mul_neg] using hlow_rg
    calc
      max (-3 * signedRhoBetaUpper rl ru bu - R * (R + 2 - (3 / 2 : ℝ) * rl) / (R + 1 / 2) * (ru - 1))
          (sidePriceReal ((1 + bu) / 2) ((rl + gl) / 2) - R * (ru - gl) / 2 - 3 * bu -
            (3 / 2 : ℝ) * jointProductUpper rl ru gl gu)
        ≤ k1Moment P :=
          max_le (by linarith [hk0_rad, hC_ge]) (by linarith [hk_id, hs0, hs3, hb.2, hup_rg])
      _ ≤ min (-3 * signedRhoBetaLower rl ru bl + R * (R + 2 - (3 / 2 : ℝ) * rl) / (R + 1 / 2) * (ru - 1))
          (R * (ru + gu) / 2 - sidePriceReal ((1 - bl) / 2) ((rl - gu) / 2) - 3 * bl +
            (3 / 2 : ℝ) * jointProductUpper rl ru (-gu) (-gl)) :=
          le_min (by linarith [hk1_rad, hC_ge]) (by linarith [hk_id, hs2, hs1, hb.1, hneg_prod])
  set M := compensatedRadialM4 R ru
  have hM1 : 1 ≤ M :=
    (hP.one_le_fourthMoment (integrable_fourth_of_ae_abs_le hsupp)).trans
      (hP.fourthMoment_le_compensatedRadialM4 hsupp hr.2)
  have hhalf : (DInterval.ofURat ⟨1, 2⟩).mem (1 / 2 : ℝ) := by
    simpa [URat.toReal] using DInterval.mem_ofURat (q := ⟨1, 2⟩) (by decide)
  set vHi := (DInterval.sub (DInterval.divNat (DInterval.mulNat 2 (ptDI m4Hi)) 3)
    (DInterval.ofURat ⟨1, 2⟩)).hi
  have hvHi_le : 2 * M / 3 - 1 / 2 ≤ vHi.toReal := by
    have hm := (DInterval.mem_sub
      (DInterval.mem_divNat (by simpa using DInterval.mem_mulNat 2 (ptDI_mem_self m4Hi)) (by decide : 0 < 3))
      hhalf).2
    linarith [hm4_le, hm]
  obtain ⟨hQ00, hlic00, hlic01, hn00, hn01⟩ :=
    rawCapEvalOneCDI_sound (cU := ⟨4097, 10000⟩) (by decide) (by unfold URat.toReal; norm_num)
      ha1_m ha1_le hkLo_le hk_ord hkHi_le hM1 hvHi_le hsf_nn hn1_eq
  obtain ⟨_, hlic10, hlic11, hn10, hn11⟩ :=
    rawCapEvalOneCDI_sound (cU := ⟨501, 1000⟩) (by decide) (by unfold URat.toReal; norm_num)
      ha1_m ha1_le hkLo_le hk_ord hkHi_le hM1 hvHi_le hsf_nn hn2_eq
  set bestNet := SInt.max SInt.zero (SInt.max n1 n2)
  have hbest_nn : 0 ≤ bestNet.toReal := by
    dsimp [bestNet]; rw [SInt.toReal_max, SInt.toReal_zero]; exact le_max_left 0 _
  have hc0_eq : (⟨4097, 10000⟩ : URat).toReal = 4097 / 10000 := by unfold URat.toReal; norm_num
  have hc1_eq : (⟨501, 1000⟩ : URat).toReal = 501 / 1000 := by unfold URat.toReal; norm_num
  have hphi_pos : 0 < phi0Lo5To9I.hi.toReal := by
    have hm := DInterval.mem_ofURat (q := ⟨39894228, 100000000⟩) (by decide)
    exact ((DInterval.posGuard_iff _).mp hphi_pg).trans_le (hm.1.trans hm.2)
  have hphi_m : phi0Lo5To9I.mem phi0Lo5To9I.hi.toReal := by
    have hm := DInterval.mem_ofURat (q := ⟨39894228, 100000000⟩) (by decide)
    exact ⟨hm.1.trans hm.2, le_rfl⟩
  have hbox := supportGapDefect_le_of_attains_box hP hn_pos
    (c₀ := (⟨4097, 10000⟩ : URat).toReal) (c₁ := (⟨501, 1000⟩ : URat).toReal)
    (σ_hi := σ_hi) (ce_hi := ceHi5To9I.lo.toReal) (phi0_lo := phi0Lo5To9I.hi.toReal)
    (best_net := bestNet.toReal)
    hmax hsupp hR_lo hrl_pos hr hru hb hg hD_lb hE
    (by rw [hc0_eq]; norm_num) (by rwa [hc0_eq, hc1_eq])
    sigmaHi5To9I_lo_ge_sqrt10 ceHi5To9I_lo_ge hphi_pos phi0Lo5To9I_hi_le hQ00
    ⟨hlic00, hlic01, hlic10, hlic11⟩ hbest_nn
    ⟨hn00.trans (by dsimp [bestNet]; rw [SInt.toReal_max, SInt.toReal_max]; exact (le_max_left _ _).trans (le_max_right _ _)),
     hn01.trans (by dsimp [bestNet]; rw [SInt.toReal_max, SInt.toReal_max]; exact (le_max_left _ _).trans (le_max_right _ _)),
     hn10.trans (by dsimp [bestNet]; rw [SInt.toReal_max, SInt.toReal_max]; exact (le_max_right _ _).trans (le_max_right _ _)),
     hn11.trans (by dsimp [bestNet]; rw [SInt.toReal_max, SInt.toReal_max]; exact (le_max_right _ _).trans (le_max_right _ _))⟩
  have hdcap_m := (DInterval.mem_divNat
    (DInterval.mem_divPos hphi_pg
      (by simpa using DInterval.mem_mulNat 6 (ptDI_mem_self bestNet)) hphi_m) hn_pos).2
  exact hbox.trans (by simpa [show (6 / phi0Lo5To9I.hi.toReal) * bestNet.toReal / (n : ℝ) =
    ((6 * bestNet.toReal) / phi0Lo5To9I.hi.toReal) / (n : ℝ) by ring] using hdcap_m)

theorem checkRect2dTree5To9DI_sound {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {tree : Rect2DTree}
    {plI puI vI qlI quI s0lI s0uI s1lI s1uI rcapI : DInterval}
    {o0uHi o1uHi dcapHi : SInt} {hasDcap : Bool}
    {l0U u0U l1U u1U newA0MinU newA0MaxU newA1MinU newA1MaxU newDLbU : URat}
    {p_l p_u s0l s0u s1l s1u r_cap a₀ a₁ : ℝ}
    (h : checkRect2dTree5To9DI tree plI puI vI qlI quI s0lI s0uI s1lI s1uI
      o0uHi o1uHi rcapI hasDcap dcapHi l0U u0U l1U u1U
      newA0MinU newA0MaxU newA1MinU newA1MaxU newDLbU = true)
    (hunit_pl : UnitIntervalDI plI) (hunit_pu : UnitIntervalDI puI)
    (hpl0 : 0 ≤ p_l) (hpu1 : p_u ≤ 1)
    (hpl_pos : 0 < p_l) (hql_pos : 0 < 1 - p_u)
    (hpl_m : plI.mem p_l) (hpu_m : puI.mem p_u)
    (hql_m : qlI.mem (1 - p_u)) (hqu_m : quI.mem (1 - p_l))
    (hv_lo_nn : 0 ≤ vI.lo.toReal) (hv_ord : vI.lo.toReal ≤ vI.hi.toReal)
    (hv_m : vI.mem ((P (Ioi (0 : ℝ)) : ℝ) * (1 - (P (Ioi (0 : ℝ)) : ℝ))))
    (hp : (P (Ioi (0 : ℝ)) : ℝ) ∈ Icc p_l p_u)
    (hs0l0 : 0 ≤ s0l) (hs0l_m : s0lI.mem s0l) (hs0u_m : s0uI.mem s0u)
    (hs₀ : (∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P) ∈ Icc s0l s0u)
    (hs1l0 : 0 ≤ s1l) (hs1l_m : s1lI.mem s1l) (hs1u_m : s1uI.mem s1u)
    (hs₁ : (∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P) ∈ Icc s1l s1u)
    (hrcap_m : rcapI.mem r_cap) (hρ_le : thirdAbsoluteMoment P ≤ r_cap)
    (ho0 : ∀ᵐ u ∂Mixture.negativeSignNoise P, -max 0 o0uHi.toReal ≤ u)
    (ho1 : ∀ᵐ u ∂Mixture.positiveSignNoise P, u ≤ max 0 o1uHi.toReal)
    (hb0 : ∀ᵐ u ∂Mixture.negativeSignNoise P, u ≤ a₀)
    (hb1 : ∀ᵐ u ∂Mixture.positiveSignNoise P, -a₁ ≤ u)
    (hdcap_ok : hasDcap = true → supportGapDefect P ≤ dcapHi.toReal)
    (hsc_ineq :
      let p := (P (Ioi (0 : ℝ)) : ℝ)
      let q := 1 - p
      let s0v := ∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P
      let s1v := ∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P
      bernoulliDefectSq sigmaLo5To9Real p + 6 * (p * q) * inwardConcaveF a₀ a₁ +
        q * ((3 * p * (sigmaLo5To9Real + 3) - (sigmaLo5To9Real + 7) * a₀) * s0v +
          (sigmaLo5To9Real + 1) * s0v ^ 2 / a₀) +
        p * ((3 * q * (sigmaLo5To9Real + 1) - (sigmaLo5To9Real + 5) * a₁) * s1v +
          (sigmaLo5To9Real - 1) * s1v ^ 2 / a₁) ≤
          supportGapDefect P * (signScaleH P) ^ 3)
    (hl0_v : l0U.valid = true) (hu0_v : u0U.valid = true)
    (hl1_v : l1U.valid = true) (hu1_v : u1U.valid = true)
    (ha0_in : a₀ ∈ Icc l0U.toReal u0U.toReal)
    (ha1_in : a₁ ∈ Icc l1U.toReal u1U.toReal) :
    newA0MinU.valid = true ∧ newA0MaxU.valid = true ∧
      newA1MinU.valid = true ∧ newA1MaxU.valid = true ∧ newDLbU.valid = true ∧
      a₀ ∈ Icc newA0MinU.toReal newA0MaxU.toReal ∧
      a₁ ∈ Icc newA1MinU.toReal newA1MaxU.toReal ∧
      newDLbU.toReal ≤ supportGapDefect P := by
  induction tree generalizing l0U u0U l1U u1U with
  | splitA0 cutU left right ihl ihr =>
    unfold checkRect2dTree5To9DI at h
    simp only [Bool.and_eq_true] at h
    rcases h with ⟨⟨⟨⟨hcut_v, _⟩, _⟩, hleft⟩, hright⟩
    rcases le_total a₀ cutU.toReal with hle | hge
    · exact ihl hleft hl0_v hcut_v hl1_v hu1_v ⟨ha0_in.1, hle⟩ ha1_in
    · exact ihr hright hcut_v hu0_v hl1_v hu1_v ⟨hge, ha0_in.2⟩ ha1_in
  | splitA1 cutU left right ihl ihr =>
    unfold checkRect2dTree5To9DI at h
    simp only [Bool.and_eq_true] at h
    rcases h with ⟨⟨⟨⟨hcut_v, _⟩, _⟩, hleft⟩, hright⟩
    rcases le_total a₁ cutU.toReal with hle | hge
    · exact ihl hleft hl0_v hu0_v hl1_v hcut_v ha0_in ⟨ha1_in.1, hle⟩
    · exact ihr hright hl0_v hu0_v hcut_v hu1_v ha0_in ⟨hge, ha1_in.2⟩
  | pruneOut =>
    exfalso
    unfold checkRect2dTree5To9DI at h
    dsimp only at h
    simp only [Bool.or_eq_true, SInt.blt_iff] at h
    have hb0_u : ∀ᵐ u ∂Mixture.negativeSignNoise P, -max 0 o0uHi.toReal ≤ u ∧ u ≤ u0U.toReal :=
      ho0.and (hb0.mono fun u hu => hu.trans ha0_in.2)
    have hb1_u : ∀ᵐ u ∂Mixture.positiveSignNoise P, -u1U.toReal ≤ u ∧ u ≤ max 0 o1uHi.toReal :=
      (hb1.mono fun u hu => (neg_le_neg ha1_in.2).trans hu).and ho1
    rcases h with h0 | h1
    · have hw := (centered_bounded_moments measurable_id (Mixture.signNoises_centered hP).1
        (le_max_left 0 _) u0U.toReal_nonneg hb0_u).2.1
      simp only [id_eq] at hw
      have hm := (DInterval.mem_mul (ptDI_mem_self (SInt.maxZero o0uHi)) (DInterval.mem_ofURat hu0_v)).2
      rw [SInt.toReal_maxZero] at hm
      linarith [hs₀.1, hs0l_m.1, hw, hm, h0]
    · have hw := (centered_bounded_moments measurable_id (Mixture.signNoises_centered hP).2
        u1U.toReal_nonneg (le_max_left 0 _) hb1_u).2.1
      simp only [id_eq] at hw
      have hm := (DInterval.mem_mul (ptDI_mem_self (SInt.maxZero o1uHi)) (DInterval.mem_ofURat hu1_v)).2
      rw [SInt.toReal_maxZero] at hm
      have hcomm : u1U.toReal * max 0 o1uHi.toReal = max 0 o1uHi.toReal * u1U.toReal := mul_comm _ _
      linarith [hs₁.1, hs1l_m.1, hw, hm, h1, hcomm]
  | pruneRho =>
    exfalso
    unfold checkRect2dTree5To9DI at h
    dsimp only at h
    cases hex : coupledTangentRhoExcessLo5To9DI plI puI vI qlI quI s0lI s0uI s1lI s1uI
        (DInterval.ofURat u0U) (DInterval.ofURat u1U) rcapI with
    | none => rw [hex] at h; cases h
    | some ex =>
      rw [hex] at h
      have hpos : 0 < ex.toReal := by
        have := (SInt.blt_iff _ _).mp h; rwa [SInt.toReal_zero] at this
      have hex_le := coupledTangentRhoExcessLo5To9DI_sound hP hex hunit_pl hunit_pu
        hpl0 hpu1 hpl_pos hql_pos hpl_m hpu_m hql_m hqu_m hv_lo_nn hv_m hp
        hs0l0 hs0l_m hs0u_m hs₀ hs1l0 hs1l_m hs1u_m hs₁
        (DInterval.mem_ofURat hu0_v) (hb0.mono fun u hu => hu.trans ha0_in.2)
        (DInterval.mem_ofURat hu1_v) (hb1.mono fun u hu => (neg_le_neg ha1_in.2).trans hu)
        hrcap_m
      have hnp : (thirdAbsoluteMoment P - r_cap) * (signScaleH P) ^ 3 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith [hρ_le]) (pow_nonneg (signScaleH_pos hP).le 3)
      linarith
  | pruneDef =>
    exfalso
    unfold checkRect2dTree5To9DI at h
    dsimp only at h
    simp only [Bool.and_eq_true] at h
    rcases h with ⟨⟨hhd, hd_nn_b⟩, hmatch⟩
    cases hex : coupledDefectExcessLo5To9DI plI puI vI qlI quI s0lI s0uI s1lI s1uI
        (DInterval.ofURat l0U) (DInterval.ofURat u0U) (DInterval.ofURat l1U) (DInterval.ofURat u1U)
        (ptDI dcapHi) with
    | none => rw [hex] at hmatch; cases hmatch
    | some ex =>
      rw [hex] at hmatch
      have hpos : 0 < ex.toReal := by
        have := (SInt.blt_iff _ _).mp hmatch; rwa [SInt.toReal_zero] at this
      have hex_le := coupledDefectExcessLo5To9DI_sound hP hex
        hpl0 hpu1 hpl_pos hql_pos hpl_m hpu_m hql_m hqu_m hv_lo_nn hv_ord hv_m hp
        hs0l0 hs0l_m hs0u_m hs₀ hs1l0 hs1l_m hs1u_m hs₁
        l0U.toReal_nonneg (DInterval.mem_ofURat hl0_v) (DInterval.mem_ofURat hu0_v) ha0_in
        l1U.toReal_nonneg (DInterval.mem_ofURat hl1_v) (DInterval.mem_ofURat hu1_v) ha1_in
        hb0 hb1 (ptDI_mem_self dcapHi) hsc_ineq
      have hnp : (supportGapDefect P - dcapHi.toReal) * (signScaleH P) ^ 3 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith [hdcap_ok hhd]) (pow_nonneg (signScaleH_pos hP).le 3)
      linarith
  | keep =>
    unfold checkRect2dTree5To9DI at h
    dsimp only at h
    simp only [Bool.and_eq_true] at h
    rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hv1, hv2⟩, hv3⟩, hv4⟩, hv5⟩, hb1_l⟩, hb1_u⟩, hb2_l⟩, hb2_u⟩, hdlb⟩
    refine ⟨hv1, hv2, hv3, hv4, hv5,
      ⟨(URat.toReal_le_of_leVal hv1 hl0_v hb1_l).trans ha0_in.1,
       ha0_in.2.trans (URat.toReal_le_of_leVal hu0_v hv2 hb1_u)⟩,
      ⟨(URat.toReal_le_of_leVal hv3 hl1_v hb2_l).trans ha1_in.1,
       ha1_in.2.trans (URat.toReal_le_of_leVal hu1_v hv4 hb2_u)⟩, ?_⟩
    by_cases h0 : Nat.beq newDLbU.num 0 = true
    · have hnum0 : newDLbU.num = 0 := Nat.beq_eq.mp h0
      unfold URat.toReal; rw [hnum0]; simp [hP.supportGapDefect_nonneg]
    · have h0_f := Bool.eq_false_iff.mpr h0
      simp only [h0_f, Bool.false_eq_true, ↓reduceIte] at hdlb
      cases hex : coupledDefectExcessLo5To9DI plI puI vI qlI quI s0lI s0uI s1lI s1uI
          (DInterval.ofURat l0U) (DInterval.ofURat u0U) (DInterval.ofURat l1U) (DInterval.ofURat u1U)
          (DInterval.ofURat newDLbU) with
      | none => rw [hex] at hdlb; cases hdlb
      | some ex =>
        rw [hex] at hdlb
        have hnn : 0 ≤ ex.toReal := by
          have := (SInt.ble_iff _ _).mp hdlb; rwa [SInt.toReal_zero] at this
        have hex_le := coupledDefectExcessLo5To9DI_sound hP hex
          hpl0 hpu1 hpl_pos hql_pos hpl_m hpu_m hql_m hqu_m hv_lo_nn hv_ord hv_m hp
          hs0l0 hs0l_m hs0u_m hs₀ hs1l0 hs1l_m hs1u_m hs₁
          l0U.toReal_nonneg (DInterval.mem_ofURat hl0_v) (DInterval.mem_ofURat hu0_v) ha0_in
          l1U.toReal_nonneg (DInterval.mem_ofURat hl1_v) (DInterval.mem_ofURat hu1_v) ha1_in
          hb0 hb1 (DInterval.mem_ofURat hv5) hsc_ineq
        have hh3_pos : 0 < (signScaleH P) ^ 3 := pow_pos (signScaleH_pos hP) 3
        by_contra hlt
        have : (supportGapDefect P - newDLbU.toReal) * (signScaleH P) ^ 3 < 0 :=
          mul_neg_of_neg_of_pos (by linarith) hh3_pos
        linarith

/-! ## 4. Soundness of Section 5 (`MuHalfplanesDI`, LP Dual Evaluators, & `verifyRefineSteps5To9DI`) -/

/-- Semantic validity invariant of a `RefineState5To9` relative to `(P, n, p_l, p_u, s0l, s0u, s1l, s1u, r_cap, a₀, a₁)`. -/
structure ValidRefineState5To9 (P : ProbabilityMeasure ℝ) (n : Nat)
    (p_l p_u s0l s0u s1l s1u r_cap a₀ a₁ : ℝ) (st : RefineState5To9) : Prop where
  unit_pl : UnitIntervalDI st.plI
  unit_pu : UnitIntervalDI st.puI
  pl0 : 0 ≤ p_l
  pu1 : p_u ≤ 1
  pl_pos : 0 < p_l
  ql_pos : 0 < 1 - p_u
  pl_m : st.plI.mem p_l
  pu_m : st.puI.mem p_u
  ql_m : st.qlI.mem (1 - p_u)
  qu_m : st.quI.mem (1 - p_l)
  v_lo_pos : 0 < st.vI.lo.toReal
  v_ord : st.vI.lo.toReal ≤ st.vI.hi.toReal
  v_m : st.vI.mem ((P (Ioi (0 : ℝ)) : ℝ) * (1 - (P (Ioi (0 : ℝ)) : ℝ)))
  v1m2v_m : (v1m2vBounds5To9DI st.vI).mem
    (((P (Ioi (0 : ℝ)) : ℝ) * (1 - (P (Ioi (0 : ℝ)) : ℝ))) *
      (1 - 2 * ((P (Ioi (0 : ℝ)) : ℝ) * (1 - (P (Ioi (0 : ℝ)) : ℝ)))))
  hp : (P (Ioi (0 : ℝ)) : ℝ) ∈ Icc p_l p_u
  s0l0 : 0 ≤ s0l
  s0l_m : st.s0lI.mem s0l
  s0u_m : st.s0uI.mem s0u
  hs₀ : (∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P) ∈ Icc s0l s0u
  s1l0 : 0 ≤ s1l
  s1l_m : st.s1lI.mem s1l
  s1u_m : st.s1uI.mem s1u
  hs₁ : (∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P) ∈ Icc s1l s1u
  hl_pos : 0 < st.hlPt.lo.toReal
  hl_eq : st.hlPt.lo = st.hlPt.hi
  hu_eq : st.huPt.lo = st.huPt.hi
  h_in : signScaleH P ∈ Icc st.hlPt.lo.toReal st.huPt.hi.toReal
  rcap_m : st.rcapI.mem r_cap
  rcap_hi_75 : st.rcapI.hi.toReal ≤ 7 / 5
  ρ_le : thirdAbsoluteMoment P ≤ r_cap
  a0Min_v : st.a0MinU.valid = true
  a0Max_v : st.a0MaxU.valid = true
  a1Min_v : st.a1MinU.valid = true
  a1Max_v : st.a1MaxU.valid = true
  a0_in : a₀ ∈ Icc st.a0MinU.toReal st.a0MaxU.toReal
  a1_in : a₁ ∈ Icc st.a1MinU.toReal st.a1MaxU.toReal
  b0 : ∀ᵐ u ∂Mixture.negativeSignNoise P, u ≤ a₀
  b1 : ∀ᵐ u ∂Mixture.positiveSignNoise P, -a₁ ≤ u
  r_v : st.rUrat.valid = true
  r_lo : (41 / 20 : ℝ) ≤ st.rUrat.toReal
  r_hi : st.rUrat.toReal ≤ 5 / 2
  supp : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ st.rUrat.toReal
  dcap_ok : st.hasDcap = true → 0 ≤ st.dcapHi.toReal ∧ supportGapDefect P ≤ st.dcapHi.toReal
  dLb_v : st.dLbU.valid = true
  dLb_le : st.dLbU.toReal ≤ supportGapDefect P
  hp_def :
    let p := (P (Ioi (0 : ℝ)) : ℝ)
    let q := 1 - p
    let s0v := ∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P
    let s1v := ∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P
    bernoulliDefectSq sigmaLo5To9Real p + 6 * (p * q) * inwardConcaveF a₀ a₁ +
      q * s0v * (3 * p * (sigmaLo5To9Real + 3) - 6 * a₀) +
      p * s1v * (3 * q * (sigmaLo5To9Real + 1) - 6 * a₁) -
      (sigmaLo5To9Real + 1) * q * (∫ x : ℝ, x ^ 3 ∂Mixture.negativeSignNoise P) +
      (sigmaLo5To9Real - 1) * p * (∫ x : ℝ, x ^ 3 ∂Mixture.positiveSignNoise P) ≤
        supportGapDefect P * (signScaleH P) ^ 3
  sc_def :
    let p := (P (Ioi (0 : ℝ)) : ℝ)
    let q := 1 - p
    let s0v := ∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P
    let s1v := ∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P
    bernoulliDefectSq sigmaLo5To9Real p + 6 * (p * q) * inwardConcaveF a₀ a₁ +
      q * ((3 * p * (sigmaLo5To9Real + 3) - (sigmaLo5To9Real + 7) * a₀) * s0v +
        (sigmaLo5To9Real + 1) * s0v ^ 2 / a₀) +
      p * ((3 * q * (sigmaLo5To9Real + 1) - (sigmaLo5To9Real + 5) * a₁) * s1v +
        (sigmaLo5To9Real - 1) * s1v ^ 2 / a₁) ≤
        supportGapDefect P * (signScaleH P) ^ 3

/-- Semantic validity of `MuHalfplanesDI` returned by `computeMuBoxAndHalfplanes5To9DI`. -/
structure ValidMuHalfplanes5To9 (P : ProbabilityMeasure ℝ)
    (p_l p_u a₀ a₁ : ℝ) (hasDcap : Bool) (mh : MuHalfplanesDI) : Prop where
  a0Max_mem : mh.a0MaxPt.mem mh.a0MaxPt.lo.toReal
  a1Max_mem : mh.a1MaxPt.mem mh.a1MaxPt.lo.toReal
  a0_le : a₀ ≤ mh.a0MaxPt.lo.toReal
  a1_le : a₁ ≤ mh.a1MaxPt.lo.toReal
  mu0_m : mh.mu0I.mem (∫ x : ℝ, x ^ 3 ∂Mixture.negativeSignNoise P)
  mu1_m : mh.mu1I.mem (∫ x : ℝ, x ^ 3 ∂Mixture.positiveSignNoise P)
  pm_m : mh.pmI.mem ((p_l + p_u) / 2)
  qm_m : mh.qmI.mem (1 - (p_l + p_u) / 2)
  ep_m : mh.epI.mem ((p_u - p_l) / 2)
  v1m2v_m : mh.v1m2vI.mem
    (((P (Ioi (0 : ℝ)) : ℝ) * (1 - (P (Ioi (0 : ℝ)) : ℝ))) *
      (1 - 2 * ((P (Ioi (0 : ℝ)) : ℝ) * (1 - (P (Ioi (0 : ℝ)) : ℝ)))))
  a1_hp_m : mh.a1Hp.mem (-(1 - (p_l + p_u) / 2))
  b1_hp_m : mh.b1Hp.mem ((p_l + p_u) / 2)
  rhs1_ok :
    -(1 - (p_l + p_u) / 2) * (∫ x : ℝ, x ^ 3 ∂Mixture.negativeSignNoise P) +
      ((p_l + p_u) / 2) * (∫ x : ℝ, x ^ 3 ∂Mixture.positiveSignNoise P) ≤ mh.rhsRhoHi.toReal
  a2_hp_m : hasDcap = true → mh.a2Hp.mem (-(sigmaLo5To9Real + 1) * (1 - (p_l + p_u) / 2))
  b2_hp_m : hasDcap = true → mh.b2Hp.mem ((sigmaLo5To9Real - 1) * ((p_l + p_u) / 2))
  rhs2_ok : hasDcap = true →
    -(sigmaLo5To9Real + 1) * (1 - (p_l + p_u) / 2) * (∫ x : ℝ, x ^ 3 ∂Mixture.negativeSignNoise P) +
      (sigmaLo5To9Real - 1) * ((p_l + p_u) / 2) * (∫ x : ℝ, x ^ 3 ∂Mixture.positiveSignNoise P) ≤
      mh.rhsDefHi.toReal

theorem computeMuBoxAndHalfplanes5To9DI_sound {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : Nat} {p_l p_u s0l s0u s1l s1u r_cap a₀ a₁ : ℝ} {st : RefineState5To9} {mh : MuHalfplanesDI}
    (hst : ValidRefineState5To9 P n p_l p_u s0l s0u s1l s1u r_cap a₀ a₁ st)
    (h : computeMuBoxAndHalfplanes5To9DI st.plI st.puI st.vI st.qlI st.quI
      st.s0lI st.s0uI st.s1lI st.s1uI st.huPt
      st.rUrat st.a0MinU st.a0MaxU st.a1MinU st.a1MaxU
      st.rcapI st.hasDcap st.dcapHi = some mh) :
    ValidMuHalfplanes5To9 P p_l p_u a₀ a₁ st.hasDcap mh := by
  unfold computeMuBoxAndHalfplanes5To9DI at h
  obtain ⟨hval_g, h⟩ := guard_cond_eq_some h
  obtain ⟨ho_nn_g, h⟩ := guard_cond_eq_some h
  obtain ⟨hmu_ord_g, h⟩ := guard_cond_eq_some h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at ho_nn_g hmu_ord_g
  rcases ho_nn_g with ⟨ho0_nb, ho1_nb⟩
  set rI := DInterval.ofURat st.rUrat
  set o0uHi := (DInterval.sub (DInterval.mul st.huPt rI) st.plI).hi
  set o1uHi := (DInterval.sub (DInterval.mul st.huPt rI) st.qlI).hi
  have ho0_nn : 0 ≤ o0uHi.toReal := by
    by_contra hlt; apply Bool.eq_false_iff.mp ho0_nb
    exact (SInt.blt_iff _ _).mpr (by rw [SInt.toReal_zero]; exact not_le.mp hlt)
  have ho1_nn : 0 ≤ o1uHi.toReal := by
    by_contra hlt; apply Bool.eq_false_iff.mp ho1_nb
    exact (SInt.blt_iff _ _).mpr (by rw [SInt.toReal_zero]; exact not_le.mp hlt)
  have hhu_m : st.huPt.mem st.huPt.hi.toReal := by
    refine ⟨?_, le_rfl⟩; rw [hst.hu_eq]
  have hr_m := DInterval.mem_ofURat hst.r_v
  obtain ⟨_, _, hout0, hout1⟩ := signNoise_outward_bounds_of_ae_abs_le hP hst.supp
  have ho0_ge : max 0 (signScaleH P * st.rUrat.toReal - (P (Ioi (0 : ℝ)) : ℝ)) ≤ o0uHi.toReal := by
    refine max_le ho0_nn ?_
    have hm := (DInterval.mem_sub (DInterval.mem_mul hhu_m hr_m) hst.pl_m).2
    have hhr : signScaleH P * st.rUrat.toReal ≤ st.huPt.hi.toReal * st.rUrat.toReal :=
      mul_le_mul_of_nonneg_right hst.h_in.2 st.rUrat.toReal_nonneg
    linarith [hst.hp.1, hhr, hm]
  have ho1_ge : max 0 (signScaleH P * st.rUrat.toReal - (1 - (P (Ioi (0 : ℝ)) : ℝ))) ≤ o1uHi.toReal := by
    refine max_le ho1_nn ?_
    have hm := (DInterval.mem_sub (DInterval.mem_mul hhu_m hr_m) hst.ql_m).2
    have hhr : signScaleH P * st.rUrat.toReal ≤ st.huPt.hi.toReal * st.rUrat.toReal :=
      mul_le_mul_of_nonneg_right hst.h_in.2 st.rUrat.toReal_nonneg
    linarith [hst.hp.2, hhr, hm]
  set a0MaxI := DInterval.ofURat st.a0MaxU
  set a1MaxI := DInterval.ofURat st.a1MaxU
  set a0MaxPt := ptDI a0MaxI.hi
  set a1MaxPt := ptDI a1MaxI.hi
  have ha0Max_ge : a₀ ≤ a0MaxI.hi.toReal := hst.a0_in.2.trans (DInterval.mem_ofURat hst.a0Max_v).2
  have ha1Max_ge : a₁ ≤ a1MaxI.hi.toReal := hst.a1_in.2.trans (DInterval.mem_ofURat hst.a1Max_v).2
  have ha0Max_nn : 0 ≤ a0MaxI.hi.toReal :=
    (st.a0MinU.toReal_nonneg.trans hst.a0_in.1).trans ha0Max_ge
  have ha1Max_nn : 0 ≤ a1MaxI.hi.toReal :=
    (st.a1MinU.toReal_nonneg.trans hst.a1_in.1).trans ha1Max_ge
  have hbdd0 : ∀ᵐ u ∂Mixture.negativeSignNoise P, -o0uHi.toReal ≤ u ∧ u ≤ a0MaxI.hi.toReal :=
    (hout0.mono fun u hu => (neg_le_neg ho0_ge).trans hu).and (hst.b0.mono fun u hu => hu.trans ha0Max_ge)
  have hbdd1 : ∀ᵐ u ∂Mixture.positiveSignNoise P, -a1MaxI.hi.toReal ≤ u ∧ u ≤ o1uHi.toReal :=
    (hst.b1.mono fun u hu => (neg_le_neg ha1Max_ge).trans hu).and (hout1.mono fun u hu => hu.trans ho1_ge)
  have hcbm0 := centered_bounded_moments measurable_id (Mixture.signNoises_centered hP).1 ho0_nn ha0Max_nn hbdd0
  have hcbm1 := centered_bounded_moments measurable_id (Mixture.signNoises_centered hP).2 ha1Max_nn ho1_nn hbdd1
  simp only [id_eq] at hcbm0 hcbm1
  set s₀ := ∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P
  set s₁ := ∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P
  set μ₀ := ∫ x : ℝ, x ^ 3 ∂Mixture.negativeSignNoise P
  set μ₁ := ∫ x : ℝ, x ^ 3 ∂Mixture.positiveSignNoise P
  -- `mu0I.mem μ₀`:
  have hmu0_lo : (if SInt.blt SInt.zero o0uHi then
      (DInterval.sub (DInterval.divPos (DInterval.sq st.s0lI) (ptDI o0uHi))
        (DInterval.mul (ptDI o0uHi) st.s0uI)).lo else SInt.zero).toReal ≤ μ₀ := by
    by_cases hpos : SInt.blt SInt.zero o0uHi = true
    · simp only [hpos, ↓reduceIte]
      have ho0_pos : 0 < o0uHi.toReal := by
        have := (SInt.blt_iff _ _).mp hpos; rwa [SInt.toReal_zero] at this
      have ho0_pg : (ptDI o0uHi).posGuard = true := (DInterval.posGuard_iff _).mpr ho0_pos
      have hm := (DInterval.mem_sub
        (DInterval.mem_divPos ho0_pg (DInterval.mem_sq hst.s0l_m) (ptDI_mem_self o0uHi))
        (DInterval.mem_mul (ptDI_mem_self o0uHi) hst.s0u_m)).1
      have hsq_m : s0l ^ 2 / o0uHi.toReal ≤ s₀ ^ 2 / o0uHi.toReal :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ hst.s0l0 hst.hs₀.1 2) ho0_pos.le
      have hpr_m : o0uHi.toReal * s₀ ≤ o0uHi.toReal * s0u :=
        mul_le_mul_of_nonneg_left hst.hs₀.2 ho0_pos.le
      linarith [hm, hsq_m, hpr_m, hcbm0.2.2.2.1 ho0_pos]
    · have hpos_f := Bool.eq_false_iff.mpr hpos
      simp only [hpos_f, Bool.false_eq_true, ↓reduceIte, SInt.toReal_zero]
      have ho0_eq0 : o0uHi.toReal = 0 := by
        have hle : o0uHi.toReal ≤ 0 := by
          by_contra hgt; apply hpos
          exact (SInt.blt_iff _ _).mpr (by rw [SInt.toReal_zero]; exact lt_of_not_ge hgt)
        linarith
      exact integral_nonneg_of_ae (hbdd0.mono fun u hu => by rw [ho0_eq0, neg_zero] at hu; positivity [hu.1])
  have hmu0_hi : μ₀ ≤ (if a0MaxPt.posGuard then
      (DInterval.sub (DInterval.mul a0MaxPt st.s0uI)
        (DInterval.divPos (DInterval.sq st.s0lI) a0MaxPt)).hi else SInt.zero).toReal := by
    by_cases hpg : a0MaxPt.posGuard = true
    · simp only [hpg, ↓reduceIte]
      have ha0_pos : 0 < a0MaxI.hi.toReal := (DInterval.posGuard_iff a0MaxPt).mp hpg
      have hm := (DInterval.mem_sub
        (DInterval.mem_mul (ptDI_mem_self a0MaxI.hi) hst.s0u_m)
        (DInterval.mem_divPos hpg (DInterval.mem_sq hst.s0l_m) (ptDI_mem_self a0MaxI.hi))).2
      have hsq_m : s0l ^ 2 / a0MaxI.hi.toReal ≤ s₀ ^ 2 / a0MaxI.hi.toReal :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ hst.s0l0 hst.hs₀.1 2) ha0_pos.le
      have hpr_m : a0MaxI.hi.toReal * s₀ ≤ a0MaxI.hi.toReal * s0u :=
        mul_le_mul_of_nonneg_left hst.hs₀.2 ha0_pos.le
      linarith [hm, hsq_m, hpr_m, hcbm0.2.2.2.2.2.1 ha0_pos]
    · have hpg_f := Bool.eq_false_iff.mpr hpg
      simp only [hpg_f, Bool.false_eq_true, ↓reduceIte, SInt.toReal_zero]
      have ha0_eq0 : a0MaxI.hi.toReal = 0 := by
        have hle : a0MaxI.hi.toReal ≤ 0 := by
          by_contra hgt; exact hpg ((DInterval.posGuard_iff a0MaxPt).mpr (lt_of_not_ge hgt))
        linarith
      have hae : ∀ᵐ u ∂Mixture.negativeSignNoise P, u ^ 3 ≤ 0 :=
        hbdd0.mono fun u hu => by rw [ha0_eq0] at hu; exact Odd.pow_nonpos (by decide) hu.2
      exact (integral_mono_ae (Mixture.signNoises_integrable_cube hP).1 (integrable_const 0) hae).trans_eq
        (integral_zero ℝ ℝ)
  -- `mu1I.mem μ₁`:
  have hmu1_lo : (if a1MaxPt.posGuard then
      (DInterval.sub (DInterval.divPos (DInterval.sq st.s1lI) a1MaxPt)
        (DInterval.mul a1MaxPt st.s1uI)).lo else SInt.zero).toReal ≤ μ₁ := by
    by_cases hpg : a1MaxPt.posGuard = true
    · simp only [hpg, ↓reduceIte]
      have ha1_pos : 0 < a1MaxI.hi.toReal := (DInterval.posGuard_iff a1MaxPt).mp hpg
      have hm := (DInterval.mem_sub
        (DInterval.mem_divPos hpg (DInterval.mem_sq hst.s1l_m) (ptDI_mem_self a1MaxI.hi))
        (DInterval.mem_mul (ptDI_mem_self a1MaxI.hi) hst.s1u_m)).1
      have hsq_m : s1l ^ 2 / a1MaxI.hi.toReal ≤ s₁ ^ 2 / a1MaxI.hi.toReal :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ hst.s1l0 hst.hs₁.1 2) ha1_pos.le
      have hpr_m : a1MaxI.hi.toReal * s₁ ≤ a1MaxI.hi.toReal * s1u :=
        mul_le_mul_of_nonneg_left hst.hs₁.2 ha1_pos.le
      linarith [hm, hsq_m, hpr_m, hcbm1.2.2.2.1 ha1_pos]
    · have hpg_f := Bool.eq_false_iff.mpr hpg
      simp only [hpg_f, Bool.false_eq_true, ↓reduceIte, SInt.toReal_zero]
      have ha1_eq0 : a1MaxI.hi.toReal = 0 := by
        have hle : a1MaxI.hi.toReal ≤ 0 := by
          by_contra hgt; exact hpg ((DInterval.posGuard_iff a1MaxPt).mpr (lt_of_not_ge hgt))
        linarith
      exact integral_nonneg_of_ae (hbdd1.mono fun u hu => by rw [ha1_eq0, neg_zero] at hu; positivity [hu.1])
  have hmu1_hi : μ₁ ≤ (if SInt.blt SInt.zero o1uHi then
      (DInterval.sub (DInterval.mul (ptDI o1uHi) st.s1uI)
        (DInterval.divPos (DInterval.sq st.s1lI) (ptDI o1uHi))).hi else SInt.zero).toReal := by
    by_cases hpos : SInt.blt SInt.zero o1uHi = true
    · simp only [hpos, ↓reduceIte]
      have ho1_pos : 0 < o1uHi.toReal := by
        have := (SInt.blt_iff _ _).mp hpos; rwa [SInt.toReal_zero] at this
      have ho1_pg : (ptDI o1uHi).posGuard = true := (DInterval.posGuard_iff _).mpr ho1_pos
      have hm := (DInterval.mem_sub
        (DInterval.mem_mul (ptDI_mem_self o1uHi) hst.s1u_m)
        (DInterval.mem_divPos ho1_pg (DInterval.mem_sq hst.s1l_m) (ptDI_mem_self o1uHi))).2
      have hsq_m : s1l ^ 2 / o1uHi.toReal ≤ s₁ ^ 2 / o1uHi.toReal :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ hst.s1l0 hst.hs₁.1 2) ho1_pos.le
      have hpr_m : o1uHi.toReal * s₁ ≤ o1uHi.toReal * s1u :=
        mul_le_mul_of_nonneg_left hst.hs₁.2 ho1_pos.le
      linarith [hm, hsq_m, hpr_m, hcbm1.2.2.2.2.2.1 ho1_pos]
    · have hpos_f := Bool.eq_false_iff.mpr hpos
      simp only [hpos_f, Bool.false_eq_true, ↓reduceIte, SInt.toReal_zero]
      have ho1_eq0 : o1uHi.toReal = 0 := by
        have hle : o1uHi.toReal ≤ 0 := by
          by_contra hgt; apply hpos
          exact (SInt.blt_iff _ _).mpr (by rw [SInt.toReal_zero]; exact lt_of_not_ge hgt)
        linarith
      have hae : ∀ᵐ u ∂Mixture.positiveSignNoise P, u ^ 3 ≤ 0 :=
        hbdd1.mono fun u hu => by rw [ho1_eq0] at hu; exact Odd.pow_nonpos (by decide) hu.2
      exact (integral_mono_ae (Mixture.signNoises_integrable_cube hP).2 (integrable_const 0) hae).trans_eq
        (integral_zero ℝ ℝ)
  -- Halfplane 1 (`ρ` halfplane):
  set p := (P (Ioi (0 : ℝ)) : ℝ)
  set q := 1 - p
  set p_m := (p_l + p_u) / 2
  set q_m := 1 - p_m
  set ep := (p_u - p_l) / 2
  have h1 : (DInterval.ofNat 1).mem (1 : ℝ) := by simpa using DInterval.mem_ofNat 1
  have hpm_m : (DInterval.divNat (DInterval.add st.plI st.puI) 2).mem p_m :=
    DInterval.mem_divNat (DInterval.mem_add hst.pl_m hst.pu_m) (by decide)
  have hqm_m : (DInterval.sub (DInterval.ofNat 1) (DInterval.divNat (DInterval.add st.plI st.puI) 2)).mem q_m :=
    DInterval.mem_sub h1 hpm_m
  have hep_m : (DInterval.divNat (DInterval.sub st.puI st.plI) 2).mem ep :=
    DInterval.mem_divNat (DInterval.mem_sub hst.pu_m hst.pl_m) (by decide)
  have hhu3_hi : (signScaleH P) ^ 3 ≤ (DInterval.pow st.huPt 3).hi.toReal :=
    (pow_le_pow_left₀ (signScaleH_pos hP).le hst.h_in.2 3).trans (DInterval.mem_pow hhu_m 3).2
  set mu0Lo := if SInt.blt SInt.zero o0uHi then
    (DInterval.sub (DInterval.divPos (DInterval.sq st.s0lI) (ptDI o0uHi))
      (DInterval.mul (ptDI o0uHi) st.s0uI)).lo else SInt.zero
  set mu0Hi := if a0MaxPt.posGuard then
    (DInterval.sub (DInterval.mul a0MaxPt st.s0uI)
      (DInterval.divPos (DInterval.sq st.s0lI) a0MaxPt)).hi else SInt.zero
  set mu1Lo := if a1MaxPt.posGuard then
    (DInterval.sub (DInterval.divPos (DInterval.sq st.s1lI) a1MaxPt)
      (DInterval.mul a1MaxPt st.s1uI)).lo else SInt.zero
  set mu1Hi := if SInt.blt SInt.zero o1uHi then
    (DInterval.sub (DInterval.mul (ptDI o1uHi) st.s1uI)
      (DInterval.divPos (DInterval.sq st.s1lI) (ptDI o1uHi))).hi else SInt.zero
  have hrhs1 :
      -q_m * μ₀ + p_m * μ₁ ≤
      (SInt.add
        (SInt.sub (SInt.sub (DInterval.mul st.rcapI (ptDI (DInterval.pow st.huPt 3).hi)).hi
          (v1m2vBounds5To9DI st.vI).lo)
          (DInterval.mulNat 3 (DInterval.mul (ptDI st.vI.lo) (DInterval.add st.s0lI st.s1lI))).lo)
        (DInterval.mul (DInterval.divNat (DInterval.sub st.puI st.plI) 2)
          (ptDI (SInt.max
            (diAbs5To9 (DInterval.add (ptDI mu0Lo) (ptDI mu1Lo))).hi
            (diAbs5To9 (DInterval.add (ptDI mu0Hi) (ptDI mu1Hi))).hi))).hi).toReal := by
    have hrho_eq := rho_mul_signScaleH_cube_eq hP
    dsimp only at hrho_eq
    have hr_ub : thirdAbsoluteMoment P * (signScaleH P) ^ 3 ≤
        (DInterval.mul st.rcapI (ptDI (DInterval.pow st.huPt 3).hi)).hi.toReal := by
      have hm := (DInterval.mem_mul hst.rcap_m (ptDI_mem_self (DInterval.pow st.huPt 3).hi)).2
      exact (mul_le_mul hst.ρ_le hhu3_hi (pow_nonneg (signScaleH_pos hP).le 3)
        (hP.thirdAbsoluteMoment_pos.le.trans hst.ρ_le)).trans hm
    have h3vs : (DInterval.mulNat 3 (DInterval.mul (ptDI st.vI.lo) (DInterval.add st.s0lI st.s1lI))).lo.toReal ≤
        3 * (p * q) * (s₀ + s₁) := by
      have hm := (DInterval.mem_mulNat 3 (DInterval.mem_mul (ptDI_mem_self st.vI.lo)
        (DInterval.mem_add hst.s0l_m hst.s1l_m))).1
      have hvs : st.vI.lo.toReal * (s0l + s1l) ≤ (p * q) * (s₀ + s₁) :=
        mul_le_mul hst.v_m.1 (by linarith [hst.hs₀.1, hst.hs₁.1])
          (by linarith [hst.s0l0, hst.s1l0]) (hst.v_lo_pos.le.trans hst.v_m.1)
      simpa [mul_assoc] using hm.trans (mul_le_mul_of_nonneg_left hvs (by norm_num))
    have hsum_abs : |μ₀ + μ₁| ≤
        (SInt.max (diAbs5To9 (DInterval.add (ptDI mu0Lo) (ptDI mu1Lo))).hi
          (diAbs5To9 (DInterval.add (ptDI mu0Hi) (ptDI mu1Hi))).hi).toReal := by
      rw [SInt.toReal_max]
      refine (abs_le_max_abs_endpoints (l := mu0Lo.toReal + mu1Lo.toReal) (u := mu0Hi.toReal + mu1Hi.toReal)
        ⟨add_le_add hmu0_lo hmu1_lo, add_le_add hmu0_hi hmu1_hi⟩).trans ?_
      exact max_le_max
        (mem_diAbs5To9 (DInterval.mem_add (ptDI_mem_self mu0Lo) (ptDI_mem_self mu1Lo))).2
        (mem_diAbs5To9 (DInterval.mem_add (ptDI_mem_self mu0Hi) (ptDI_mem_self mu1Hi))).2
    have hpert : |p - p_m| * |μ₀ + μ₁| ≤
        (DInterval.mul (DInterval.divNat (DInterval.sub st.puI st.plI) 2)
          (ptDI (SInt.max (diAbs5To9 (DInterval.add (ptDI mu0Lo) (ptDI mu1Lo))).hi
            (diAbs5To9 (DInterval.add (ptDI mu0Hi) (ptDI mu1Hi))).hi))).hi.toReal := by
      have hp_dev : |p - p_m| ≤ ep := abs_le.mpr ⟨by dsimp [p_m, ep]; linarith [hst.hp.1], by dsimp [p_m, ep]; linarith [hst.hp.2]⟩
      have hm := (DInterval.mem_mul hep_m
        (ptDI_mem_self (SInt.max (diAbs5To9 (DInterval.add (ptDI mu0Lo) (ptDI mu1Lo))).hi
          (diAbs5To9 (DInterval.add (ptDI mu0Hi) (ptDI mu1Hi))).hi))).2
      exact (mul_le_mul hp_dev hsum_abs (abs_nonneg _) ((abs_nonneg _).trans hp_dev)).trans hm
    have hid : -q_m * μ₀ + p_m * μ₁ = (-q * μ₀ + p * μ₁) - (p - p_m) * (μ₀ + μ₁) := by
      dsimp [q, q_m]; ring
    have habs_p : -(|p - p_m| * |μ₀ + μ₁|) ≤ (p - p_m) * (μ₀ + μ₁) := by
      rw [← abs_mul]; exact neg_abs_le _
    simp only [SInt.toReal_add, SInt.toReal_sub]
    linarith [hrho_eq, hr_ub, hst.v1m2v_m.1, h3vs, hpert, hid, habs_p]
  -- Dispatch on `st.hasDcap`:
  cases hhd : st.hasDcap
  · simp only [hhd, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
    subst h
    exact
      { a0Max_mem := ptDI_mem_self _
        a1Max_mem := ptDI_mem_self _
        a0_le := ha0Max_ge
        a1_le := ha1Max_ge
        mu0_m := ⟨hmu0_lo, hmu0_hi⟩
        mu1_m := ⟨hmu1_lo, hmu1_hi⟩
        pm_m := hpm_m
        qm_m := hqm_m
        ep_m := hep_m
        v1m2v_m := hst.v1m2v_m
        a1_hp_m := DInterval.mem_neg hqm_m
        b1_hp_m := hpm_m
        rhs1_ok := hrhs1
        a2_hp_m := fun hc => by cases hc
        b2_hp_m := fun hc => by cases hc
        rhs2_ok := fun hc => by cases hc }
  · simp only [hhd, ↓reduceIte] at h
    obtain ⟨⟨scLb, cHpLo⟩, hdef_eq, h⟩ := Option.bind_eq_some_iff.mp h
    injection h with h_eq
    subst h_eq
    have hcHp := (defectRectLbAndHpConstLo5To9DI_sound hP hdef_eq
      hst.pl0 hst.pu1 hst.pl_m hst.pu_m hst.ql_m hst.qu_m hst.v_lo_pos.le hst.v_ord hst.v_m hst.hp
      hst.s0l0 hst.s0l_m hst.s0u_m hst.hs₀ hst.s1l0 hst.s1l_m hst.s1u_m hst.hs₁
      st.a0MinU.toReal_nonneg (DInterval.mem_ofURat hst.a0Min_v) (DInterval.mem_ofURat hst.a0Max_v) hst.a0_in
      st.a1MinU.toReal_nonneg (DInterval.mem_ofURat hst.a1Min_v) (DInterval.mem_ofURat hst.a1Max_v) hst.a1_in
      hst.b0 hst.b1 hst.sc_def).2
    have hsig := sigmaLo5To9I_mem
    have hsigP1_m := DInterval.mem_add hsig h1
    have hsigM1_m := DInterval.mem_sub hsig h1
    obtain ⟨hd_nn, hd_ub⟩ := hst.dcap_ok hhd
    have hm0_abs : |μ₀| ≤ (SInt.max ⟨false, mu0Lo.mag⟩ ⟨false, mu0Hi.mag⟩).toReal := by
      rw [SInt.toReal_max, sint_toReal_abs_eq, sint_toReal_abs_eq]
      exact abs_le_max_abs_endpoints ⟨hmu0_lo, hmu0_hi⟩
    have hm1_abs : |μ₁| ≤ (SInt.max ⟨false, mu1Lo.mag⟩ ⟨false, mu1Hi.mag⟩).toReal := by
      rw [SInt.toReal_max, sint_toReal_abs_eq, sint_toReal_abs_eq]
      exact abs_le_max_abs_endpoints ⟨hmu1_lo, hmu1_hi⟩
    obtain ⟨hσ3, _⟩ := sigmaLo5To9Real_bounds
    have herr_hi :
        |p - p_m| * ((sigmaLo5To9Real + 1) * |μ₀| + (sigmaLo5To9Real - 1) * |μ₁|) ≤
        (DInterval.mul (DInterval.divNat (DInterval.sub st.puI st.plI) 2)
          (DInterval.add (DInterval.mul (DInterval.add sigmaLo5To9I (DInterval.ofNat 1))
              (ptDI (SInt.max ⟨false, mu0Lo.mag⟩ ⟨false, mu0Hi.mag⟩)))
            (DInterval.mul (DInterval.sub sigmaLo5To9I (DInterval.ofNat 1))
              (ptDI (SInt.max ⟨false, mu1Lo.mag⟩ ⟨false, mu1Hi.mag⟩))))).hi.toReal := by
      have hp_dev : |p - p_m| ≤ ep := abs_le.mpr ⟨by dsimp [p_m, ep]; linarith [hst.hp.1], by dsimp [p_m, ep]; linarith [hst.hp.2]⟩
      have hm := (DInterval.mem_mul hep_m
        (DInterval.mem_add
          (DInterval.mem_mul hsigP1_m (ptDI_mem_self (SInt.max ⟨false, mu0Lo.mag⟩ ⟨false, mu0Hi.mag⟩)))
          (DInterval.mem_mul hsigM1_m (ptDI_mem_self (SInt.max ⟨false, mu1Lo.mag⟩ ⟨false, mu1Hi.mag⟩))))).2
      have hlin : (sigmaLo5To9Real + 1) * |μ₀| + (sigmaLo5To9Real - 1) * |μ₁| ≤
          (sigmaLo5To9Real + 1) * (SInt.max ⟨false, mu0Lo.mag⟩ ⟨false, mu0Hi.mag⟩).toReal +
            (sigmaLo5To9Real - 1) * (SInt.max ⟨false, mu1Lo.mag⟩ ⟨false, mu1Hi.mag⟩).toReal :=
        add_le_add (mul_le_mul_of_nonneg_left hm0_abs (by linarith))
          (mul_le_mul_of_nonneg_left hm1_abs (by linarith))
      exact (mul_le_mul hp_dev hlin
        (add_nonneg (mul_nonneg (by linarith) (abs_nonneg _)) (mul_nonneg (by linarith) (abs_nonneg _)))
        ((abs_nonneg _).trans hp_dev)).trans hm
    have hd_h3_ub : supportGapDefect P * (signScaleH P) ^ 3 ≤
        (DInterval.mul (ptDI st.dcapHi) (ptDI (DInterval.pow st.huPt 3).hi)).hi.toReal := by
      have hm := (DInterval.mem_mul (ptDI_mem_self st.dcapHi) (ptDI_mem_self (DInterval.pow st.huPt 3).hi)).2
      exact (mul_le_mul hd_ub hhu3_hi (pow_nonneg (signScaleH_pos hP).le 3) hd_nn).trans hm
    have hrhs2 :
        -(sigmaLo5To9Real + 1) * q_m * μ₀ + (sigmaLo5To9Real - 1) * p_m * μ₁ ≤
        (SInt.add (SInt.sub (DInterval.mul (ptDI st.dcapHi) (ptDI (DInterval.pow st.huPt 3).hi)).hi cHpLo)
          (DInterval.mul (DInterval.divNat (DInterval.sub st.puI st.plI) 2)
            (DInterval.add (DInterval.mul (DInterval.add sigmaLo5To9I (DInterval.ofNat 1))
                (ptDI (SInt.max ⟨false, mu0Lo.mag⟩ ⟨false, mu0Hi.mag⟩)))
              (DInterval.mul (DInterval.sub sigmaLo5To9I (DInterval.ofNat 1))
                (ptDI (SInt.max ⟨false, mu1Lo.mag⟩ ⟨false, mu1Hi.mag⟩))))).hi).toReal := by
      have hid : -(sigmaLo5To9Real + 1) * q_m * μ₀ + (sigmaLo5To9Real - 1) * p_m * μ₁ =
          (-(sigmaLo5To9Real + 1) * q * μ₀ + (sigmaLo5To9Real - 1) * p * μ₁) -
            (p - p_m) * ((sigmaLo5To9Real + 1) * μ₀ + (sigmaLo5To9Real - 1) * μ₁) := by
        dsimp [q, q_m]; ring
      have htri : |(p - p_m) * ((sigmaLo5To9Real + 1) * μ₀ + (sigmaLo5To9Real - 1) * μ₁)| ≤
          |p - p_m| * ((sigmaLo5To9Real + 1) * |μ₀| + (sigmaLo5To9Real - 1) * |μ₁|) := by
        rw [abs_mul]
        refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) (abs_nonneg _)
        rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ sigmaLo5To9Real + 1),
          abs_of_nonneg (by linarith : 0 ≤ sigmaLo5To9Real - 1)]
      have hneg_tri := (neg_le_neg htri).trans (neg_abs_le _)
      have hhp_d := hst.hp_def
      dsimp only at hhp_d
      simp only [SInt.toReal_add, SInt.toReal_sub]
      linarith [hhp_d, hcHp, hd_h3_ub, herr_hi, hid, hneg_tri]
    exact
      { a0Max_mem := ptDI_mem_self _
        a1Max_mem := ptDI_mem_self _
        a0_le := ha0Max_ge
        a1_le := ha1Max_ge
        mu0_m := ⟨hmu0_lo, hmu0_hi⟩
        mu1_m := ⟨hmu1_lo, hmu1_hi⟩
        pm_m := hpm_m
        qm_m := hqm_m
        ep_m := hep_m
        v1m2v_m := hst.v1m2v_m
        a1_hp_m := DInterval.mem_neg hqm_m
        b1_hp_m := hpm_m
        rhs1_ok := hrhs1
        a2_hp_m := fun _ => by
          rw [show -(sigmaLo5To9Real + 1) * (1 - (p_l + p_u) / 2) = -((sigmaLo5To9Real + 1) * q_m) by
            dsimp [q_m]; ring]
          exact DInterval.mem_neg (DInterval.mem_mul hsigP1_m hqm_m)
        b2_hp_m := fun _ => DInterval.mem_mul hsigM1_m hpm_m
        rhs2_ok := fun _ => hrhs2 }

theorem evalRhoBoundsFromDual5To9DI_sound {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : Nat} {p_l p_u s0l s0u s1l s1u r_cap a₀ a₁ : ℝ} {st : RefineState5To9} {mh : MuHalfplanesDI}
    {lpRhoLo lpRhoHi : URat × URat} {rlCertU : URat} {rlLo ruHi ruCHi : SInt}
    (hst : ValidRefineState5To9 P n p_l p_u s0l s0u s1l s1u r_cap a₀ a₁ st)
    (hmh : ValidMuHalfplanes5To9 P p_l p_u a₀ a₁ st.hasDcap mh)
    (h : evalRhoBoundsFromDual5To9DI st.plI st.puI st.vI st.qlI st.quI
      st.s0lI st.s0uI st.s1lI st.s1uI st.hlPt st.huPt st.rcapI
      st.hasDcap mh lpRhoLo lpRhoHi rlCertU = some (rlLo, ruHi, ruCHi)) :
    0 < rlLo.toReal ∧ rlLo.toReal ≤ thirdAbsoluteMoment P ∧
      thirdAbsoluteMoment P ≤ ruHi.toReal ∧
      thirdAbsoluteMoment P ≤ ruCHi.toReal ∧
      ruCHi.toReal ≤ 7 / 5 := by
  unfold evalRhoBoundsFromDual5To9DI at h
  obtain ⟨hg, h⟩ := guard_cond_eq_some h
  obtain ⟨linRhoHi, hlin_hi, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨negLinRhoLo, hlin_lo, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨q0Lo, hq0_eq, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨q1Lo, hq1_eq, h⟩ := Option.bind_eq_some_iff.mp h
  simp only [forceHighSInt_eq, Option.some.injEq, Prod.mk.injEq] at h
  rcases h with ⟨hr1_eq, hr2_eq, hr3_eq⟩
  subst hr1_eq; subst hr2_eq; subst hr3_eq
  simp only [Bool.and_eq_true] at hg
  rcases hg with ⟨⟨⟨⟨hhl3_pos_b, hhl3_le_b⟩, ha0_pg⟩, ha1_pg⟩, hrlc_v⟩
  set p := (P (Ioi (0 : ℝ)) : ℝ)
  set q := 1 - p
  set v := p * q
  set s₀ := ∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P
  set s₁ := ∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P
  set μ₀ := ∫ x : ℝ, x ^ 3 ∂Mixture.negativeSignNoise P
  set μ₁ := ∫ x : ℝ, x ^ 3 ∂Mixture.positiveSignNoise P
  set p_m := (p_l + p_u) / 2
  set q_m := 1 - p_m
  set ep := (p_u - p_l) / 2
  have hhl_m : st.hlPt.mem st.hlPt.lo.toReal := ⟨le_rfl, by rw [hst.hl_eq]⟩
  have hhu_m : st.huPt.mem st.huPt.hi.toReal := ⟨by rw [hst.hu_eq], le_rfl⟩
  have hh3_m : (⟨(DInterval.pow st.hlPt 3).lo, (DInterval.pow st.huPt 3).hi⟩ : DInterval).mem ((signScaleH P) ^ 3) :=
    ⟨(DInterval.mem_pow hhl_m 3).1.trans (pow_le_pow_left₀ hst.hl_pos.le hst.h_in.1 3),
     (pow_le_pow_left₀ (signScaleH_pos hP).le hst.h_in.2 3).trans (DInterval.mem_pow hhu_m 3).2⟩
  have hrho_eq := rho_mul_signScaleH_cube_eq hP
  dsimp only at hrho_eq
  have hep0 : 0 ≤ ep := by dsimp [ep]; linarith [hst.hp.1.trans hst.hp.2]
  have hp_dev : |p - p_m| ≤ ep := abs_le.mpr ⟨by dsimp [p_m, ep]; linarith [hst.hp.1], by dsimp [p_m, ep]; linarith [hst.hp.2]⟩
  -- 1. Dual upper bound `linRhoHi`:
  have hlin_ub := evalRect2dDualHi5To9DI_sound hlin_hi hmh.mu0_m hmh.mu1_m
    hmh.a1_hp_m hmh.b1_hp_m hmh.rhs1_ok hmh.a2_hp_m hmh.b2_hp_m hmh.rhs2_ok
    (DInterval.mem_neg hmh.qm_m) hmh.pm_m hep0 hmh.ep_m.2
  have hlin_ub' : -q * μ₀ + p * μ₁ ≤ linRhoHi.toReal := by
    have hid : -q * μ₀ + p * μ₁ = -q_m * μ₀ + p_m * μ₁ + (p - p_m) * (μ₀ + μ₁) := by
      dsimp [q, q_m]; ring
    have htri : (p - p_m) * (μ₀ + μ₁) ≤ ep * |μ₀ + μ₁| := by
      have h1 := le_abs_self ((p - p_m) * (μ₀ + μ₁))
      rw [abs_mul] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right hp_dev (abs_nonneg _))
    simp only [↓reduceIte, one_mul] at hlin_ub
    dsimp only [q_m, p_m, μ₀, μ₁] at hid htri
    linarith [hid, htri, hlin_ub]
  -- 2. Dual lower bound `linRhoLo = -negLinRhoLo`:
  have hlin_lb := evalRect2dDualHi5To9DI_sound hlin_lo hmh.mu0_m hmh.mu1_m
    hmh.a1_hp_m hmh.b1_hp_m hmh.rhs1_ok hmh.a2_hp_m hmh.b2_hp_m hmh.rhs2_ok
    hmh.qm_m (DInterval.mem_neg hmh.pm_m) hep0 hmh.ep_m.2
  have hlin_lb' : (SInt.negate negLinRhoLo).toReal ≤ -q * μ₀ + p * μ₁ := by
    rw [SInt.toReal_negate]
    have hid : -(-q * μ₀ + p * μ₁) = q_m * μ₀ + (-p_m) * μ₁ + (-(p - p_m)) * (μ₀ + μ₁) := by
      dsimp [q, q_m]; ring
    have htri : (-(p - p_m)) * (μ₀ + μ₁) ≤ ep * |μ₀ + μ₁| := by
      have h1 := le_abs_self ((-(p - p_m)) * (μ₀ + μ₁))
      rw [abs_mul, abs_neg] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right hp_dev (abs_nonneg _))
    simp only [↓reduceIte, one_mul] at hlin_lb
    dsimp only [q_m, p_m, μ₀, μ₁] at hid htri
    linarith [hid, htri, hlin_lb]
  -- 3. `numRl1 ≤ ρ h^3` and `numRl2 ≤ ρ h^3`:
  have ha0_pos : 0 < mh.a0MaxPt.lo.toReal := (DInterval.posGuard_iff _).mp ha0_pg
  have ha1_pos : 0 < mh.a1MaxPt.lo.toReal := (DInterval.posGuard_iff _).mp ha1_pg
  have hcub0 : s₀ ^ 2 / mh.a0MaxPt.lo.toReal - mh.a0MaxPt.lo.toReal * s₀ ≤ -μ₀ := by
    set c := s₀ / mh.a0MaxPt.lo.toReal
    have hae : ∀ᵐ u ∂Mixture.negativeSignNoise P, 0 ≤ (mh.a0MaxPt.lo.toReal - u) * (u + c) ^ 2 :=
      hst.b0.mono fun u hu => mul_nonneg (by linarith [hmh.a0_le]) (sq_nonneg _)
    have hnn := integral_nonneg_of_ae hae
    have hexp : (fun u : ℝ => (mh.a0MaxPt.lo.toReal - u) * (u + c) ^ 2) =
        fun u : ℝ => ((-1) * u ^ 3 + (mh.a0MaxPt.lo.toReal - 2 * c) * u ^ 2) +
          ((2 * mh.a0MaxPt.lo.toReal * c - c ^ 2) * u + mh.a0MaxPt.lo.toReal * c ^ 2) := by
      funext u; ring
    have hi3 := (Mixture.signNoises_integrable_cube hP).1.const_mul (-1)
    have hi2 := (Mixture.signNoises_integrable_sq hP).1.const_mul (mh.a0MaxPt.lo.toReal - 2 * c)
    have hi1 := (Mixture.signNoises_integrable hP).1.const_mul (2 * mh.a0MaxPt.lo.toReal * c - c ^ 2)
    have hi0 := integrable_const (mh.a0MaxPt.lo.toReal * c ^ 2) (μ := (Mixture.negativeSignNoise P : Measure ℝ))
    have hi32 : Integrable (fun u : ℝ => (-1) * u ^ 3 + (mh.a0MaxPt.lo.toReal - 2 * c) * u ^ 2)
        (Mixture.negativeSignNoise P) := hi3.add hi2
    have hi10 : Integrable (fun u : ℝ => (2 * mh.a0MaxPt.lo.toReal * c - c ^ 2) * u + mh.a0MaxPt.lo.toReal * c ^ 2)
        (Mixture.negativeSignNoise P) := hi1.add hi0
    rw [hexp, integral_add hi32 hi10, integral_add hi3 hi2, integral_add hi1 hi0,
      integral_const_mul, integral_const_mul, integral_const_mul,
      (Mixture.signNoises_centered hP).1, integral_const, probReal_univ, one_smul] at hnn
    change 0 ≤ ((-1) * μ₀ + (mh.a0MaxPt.lo.toReal - 2 * c) * s₀) +
      ((2 * mh.a0MaxPt.lo.toReal * c - c ^ 2) * 0 + mh.a0MaxPt.lo.toReal * c ^ 2) at hnn
    have halg : (mh.a0MaxPt.lo.toReal - 2 * c) * s₀ + mh.a0MaxPt.lo.toReal * c ^ 2 =
        mh.a0MaxPt.lo.toReal * s₀ - s₀ ^ 2 / mh.a0MaxPt.lo.toReal := by
      dsimp [c]; field_simp [ha0_pos.ne']; ring
    linarith
  have hcub1 : s₁ ^ 2 / mh.a1MaxPt.lo.toReal - mh.a1MaxPt.lo.toReal * s₁ ≤ μ₁ := by
    set c := s₁ / mh.a1MaxPt.lo.toReal
    have hae : ∀ᵐ u ∂Mixture.positiveSignNoise P, 0 ≤ (u + mh.a1MaxPt.lo.toReal) * (u - c) ^ 2 :=
      hst.b1.mono fun u hu => mul_nonneg (by linarith [hmh.a1_le]) (sq_nonneg _)
    have hnn := integral_nonneg_of_ae hae
    have hexp : (fun u : ℝ => (u + mh.a1MaxPt.lo.toReal) * (u - c) ^ 2) =
        fun u : ℝ => (1 * u ^ 3 + (mh.a1MaxPt.lo.toReal - 2 * c) * u ^ 2) +
          ((c ^ 2 - 2 * mh.a1MaxPt.lo.toReal * c) * u + mh.a1MaxPt.lo.toReal * c ^ 2) := by
      funext u; ring
    have hi3 := (Mixture.signNoises_integrable_cube hP).2.const_mul 1
    have hi2 := (Mixture.signNoises_integrable_sq hP).2.const_mul (mh.a1MaxPt.lo.toReal - 2 * c)
    have hi1 := (Mixture.signNoises_integrable hP).2.const_mul (c ^ 2 - 2 * mh.a1MaxPt.lo.toReal * c)
    have hi0 := integrable_const (mh.a1MaxPt.lo.toReal * c ^ 2) (μ := (Mixture.positiveSignNoise P : Measure ℝ))
    have hi32 : Integrable (fun u : ℝ => 1 * u ^ 3 + (mh.a1MaxPt.lo.toReal - 2 * c) * u ^ 2)
        (Mixture.positiveSignNoise P) := hi3.add hi2
    have hi10 : Integrable (fun u : ℝ => (c ^ 2 - 2 * mh.a1MaxPt.lo.toReal * c) * u + mh.a1MaxPt.lo.toReal * c ^ 2)
        (Mixture.positiveSignNoise P) := hi1.add hi0
    rw [hexp, integral_add hi32 hi10, integral_add hi3 hi2, integral_add hi1 hi0,
      integral_const_mul, integral_const_mul, integral_const_mul,
      (Mixture.signNoises_centered hP).2, integral_const, probReal_univ, one_smul] at hnn
    change 0 ≤ (1 * μ₁ + (mh.a1MaxPt.lo.toReal - 2 * c) * s₁) +
      ((c ^ 2 - 2 * mh.a1MaxPt.lo.toReal * c) * 0 + mh.a1MaxPt.lo.toReal * c ^ 2) at hnn
    have halg : (mh.a1MaxPt.lo.toReal - 2 * c) * s₁ + mh.a1MaxPt.lo.toReal * c ^ 2 =
        mh.a1MaxPt.lo.toReal * s₁ - s₁ ^ 2 / mh.a1MaxPt.lo.toReal := by
      dsimp [c]; field_simp [ha1_pos.ne']; ring
    linarith
  have hq0_s := (convexQuadMinLoDI_sound hq0_eq (DInterval.mem_invPos ha0_pg hmh.a0Max_mem)
    (DInterval.mem_sub (by simpa using DInterval.mem_mulNat 3 hst.pl_m) hmh.a0Max_mem)
    hst.s0l_m hst.s0u_m).2
  have hq1_s := (convexQuadMinLoDI_sound hq1_eq (DInterval.mem_invPos ha1_pg hmh.a1Max_mem)
    (DInterval.mem_sub (by simpa using DInterval.mem_mulNat 3 hst.ql_m) hmh.a1Max_mem)
    hst.s1l_m hst.s1u_m).2
  have hp0 : 0 ≤ p := hst.pl0.trans hst.hp.1
  have hq0 : 0 ≤ q := by dsimp [q]; linarith [hst.hp.2, hst.pu1]
  have hq_mem : q ∈ Icc st.qlI.lo.toReal st.quI.hi.toReal :=
    ⟨hst.ql_m.1.trans (by dsimp [q]; linarith [hst.hp.2]),
     LE.le.trans (by dsimp [q]; linarith [hst.hp.1]) hst.qu_m.2⟩
  have hp_mem : p ∈ Icc st.plI.lo.toReal st.puI.hi.toReal :=
    ⟨hst.pl_m.1.trans hst.hp.1, hst.hp.2.trans hst.pu_m.2⟩
  have hg0_le : (mulNonnegIccLoDI st.qlI.lo st.quI.hi q0Lo).toReal ≤ q * (3 * p * s₀ - μ₀) := by
    refine mulNonnegIccLoDI_le hq0 hq_mem (hq0_s.trans ((convexQuadMinOnIcc_le (one_div_pos.mpr ha0_pos) hst.hs₀).trans ?_))
    have hs00 : 0 ≤ s₀ := hst.s0l0.trans hst.hs₀.1
    have : (3 * p_l - mh.a0MaxPt.lo.toReal) * s₀ ≤ (3 * p - mh.a0MaxPt.lo.toReal) * s₀ :=
      mul_le_mul_of_nonneg_right (by linarith [hst.hp.1]) hs00
    linarith [hcub0, show (1 / mh.a0MaxPt.lo.toReal) * s₀ ^ 2 = s₀ ^ 2 / mh.a0MaxPt.lo.toReal by ring]
  have hg1_le : (mulNonnegIccLoDI st.plI.lo st.puI.hi q1Lo).toReal ≤ p * (3 * q * s₁ + μ₁) := by
    refine mulNonnegIccLoDI_le hp0 hp_mem (hq1_s.trans ((convexQuadMinOnIcc_le (one_div_pos.mpr ha1_pos) hst.hs₁).trans ?_))
    have hs10 : 0 ≤ s₁ := hst.s1l0.trans hst.hs₁.1
    have : (3 * (1 - p_u) - mh.a1MaxPt.lo.toReal) * s₁ ≤ (3 * q - mh.a1MaxPt.lo.toReal) * s₁ :=
      mul_le_mul_of_nonneg_right (by dsimp [q]; linarith [hst.hp.2]) hs10
    linarith [hcub1, show (1 / mh.a1MaxPt.lo.toReal) * s₁ ^ 2 = s₁ ^ 2 / mh.a1MaxPt.lo.toReal by ring]
  set numRl1S := SInt.add mh.v1m2vI.lo (SInt.add (mulNonnegIccLoDI st.qlI.lo st.quI.hi q0Lo)
    (mulNonnegIccLoDI st.plI.lo st.puI.hi q1Lo))
  set numRl2S := SInt.add (SInt.add mh.v1m2vI.lo
    (DInterval.mulNat 3 (DInterval.mul (ptDI st.vI.lo) (DInterval.add st.s0lI st.s1lI))).lo)
    (SInt.negate negLinRhoLo)
  set h3I : DInterval := ⟨(DInterval.pow st.hlPt 3).lo, (DInterval.pow st.huPt 3).hi⟩
  have hnumRl1 : numRl1S.toReal ≤ thirdAbsoluteMoment P * (signScaleH P) ^ 3 := by
    dsimp [numRl1S]; simp only [SInt.toReal_add]
    have hid : thirdAbsoluteMoment P * (signScaleH P) ^ 3 =
        v * (1 - 2 * v) + q * (3 * p * s₀ - μ₀) + p * (3 * q * s₁ + μ₁) := by
      rw [hrho_eq]; dsimp [v]; ring
    linarith [hmh.v1m2v_m.1, hg0_le, hg1_le, hid]
  have h3vs_lo : (DInterval.mulNat 3 (DInterval.mul (ptDI st.vI.lo) (DInterval.add st.s0lI st.s1lI))).lo.toReal ≤
      3 * v * (s₀ + s₁) := by
    have hm := (DInterval.mem_mulNat 3 (DInterval.mem_mul (ptDI_mem_self st.vI.lo)
      (DInterval.mem_add hst.s0l_m hst.s1l_m))).1
    have hvs : st.vI.lo.toReal * (s0l + s1l) ≤ v * (s₀ + s₁) :=
      mul_le_mul hst.v_m.1 (by linarith [hst.hs₀.1, hst.hs₁.1])
        (by linarith [hst.s0l0, hst.s1l0]) (hst.v_lo_pos.le.trans hst.v_m.1)
    simpa [mul_assoc] using hm.trans (mul_le_mul_of_nonneg_left hvs (by norm_num))
  have hnumRl2 : numRl2S.toReal ≤ thirdAbsoluteMoment P * (signScaleH P) ^ 3 := by
    dsimp [numRl2S]; simp only [SInt.toReal_add]
    linarith [hmh.v1m2v_m.1, h3vs_lo, hlin_lb', hrho_eq]
  have hh3_pos : 0 < (signScaleH P) ^ 3 := pow_pos (signScaleH_pos hP) 3
  have hrl1_le : (divIccPosDI (ptDI numRl1S) h3I).lo.toReal ≤ thirdAbsoluteMoment P := by
    have hm := (mem_divIccPosDI (denI := h3I) hhl3_pos_b (ptDI_mem_self numRl1S) hh3_m).1
    exact hm.trans ((div_le_iff₀ hh3_pos).mpr hnumRl1)
  have hrl2_le : (divIccPosDI (ptDI numRl2S) h3I).lo.toReal ≤ thirdAbsoluteMoment P := by
    have hm := (mem_divIccPosDI (denI := h3I) hhl3_pos_b (ptDI_mem_self numRl2S) hh3_m).1
    exact hm.trans ((div_le_iff₀ hh3_pos).mpr hnumRl2)
  have hone_lo : (DInterval.ofNat 1).lo.toReal = 1 := by
    unfold DInterval.ofNat; rw [sint_false_toReal]; unfold prawitzGridScale; norm_num
  set rlBaseS := SInt.max (DInterval.ofNat 1).lo
    (SInt.max (divIccPosDI (ptDI numRl1S) h3I).lo (divIccPosDI (ptDI numRl2S) h3I).lo)
  have hrlBase_le : rlBaseS.toReal ≤ thirdAbsoluteMoment P := by
    dsimp [rlBaseS]; rw [SInt.toReal_max, SInt.toReal_max, hone_lo]
    exact max_le hP.one_le_thirdAbsoluteMoment (max_le hrl1_le hrl2_le)
  have hrlBase_pos : 0 < rlBaseS.toReal := by
    dsimp [rlBaseS]; rw [SInt.toReal_max, hone_lo]
    exact zero_lt_one.trans_le (le_max_left _ _)
  -- Optional `rlCertU` upgrade:
  set rlFinalS : SInt :=
    if Nat.blt 0 rlCertU.num then
      let rlCI := DInterval.ofURat rlCertU
      match coupledTangentRhoExcessLo5To9DI st.plI st.puI st.vI st.qlI st.quI
          st.s0lI st.s0uI st.s1lI st.s1uI mh.a0MaxPt mh.a1MaxPt rlCI with
      | some exRl => if SInt.ble SInt.zero exRl then SInt.max rlBaseS rlCI.lo else rlBaseS
      | none => rlBaseS
    else rlBaseS
  have hrl_final : 0 < rlFinalS.toReal ∧ rlFinalS.toReal ≤ thirdAbsoluteMoment P := by
    dsimp only [rlFinalS]
    by_cases hcpos : Nat.blt 0 rlCertU.num = true
    · simp only [hcpos, ↓reduceIte]
      cases hex : coupledTangentRhoExcessLo5To9DI st.plI st.puI st.vI st.qlI st.quI
          st.s0lI st.s0uI st.s1lI st.s1uI mh.a0MaxPt mh.a1MaxPt (DInterval.ofURat rlCertU) with
      | none => exact ⟨hrlBase_pos, hrlBase_le⟩
      | some exRl =>
        dsimp only
        by_cases hex0 : SInt.ble SInt.zero exRl = true
        · simp only [hex0, ↓reduceIte, SInt.toReal_max]
          have hnn : 0 ≤ exRl.toReal := by
            have := (SInt.ble_iff _ _).mp hex0; rwa [SInt.toReal_zero] at this
          have hex_s := coupledTangentRhoExcessLo5To9DI_sound hP hex hst.unit_pl hst.unit_pu
            hst.pl0 hst.pu1 hst.pl_pos hst.ql_pos hst.pl_m hst.pu_m hst.ql_m hst.qu_m
            hst.v_lo_pos.le hst.v_m hst.hp
            hst.s0l0 hst.s0l_m hst.s0u_m hst.hs₀ hst.s1l0 hst.s1l_m hst.s1u_m hst.hs₁
            hmh.a0Max_mem (hst.b0.mono fun u hu => hu.trans hmh.a0_le)
            hmh.a1Max_mem (hst.b1.mono fun u hu => (neg_le_neg hmh.a1_le).trans hu)
            (DInterval.mem_ofURat hrlc_v)
          have hcert_le : rlCertU.toReal ≤ thirdAbsoluteMoment P := by
            by_contra hlt
            have : (thirdAbsoluteMoment P - rlCertU.toReal) * (signScaleH P) ^ 3 < 0 :=
              mul_neg_of_neg_of_pos (by linarith) hh3_pos
            linarith
          exact ⟨hrlBase_pos.trans_le (le_max_left _ _),
            max_le hrlBase_le ((DInterval.mem_ofURat hrlc_v).1.trans hcert_le)⟩
        · simp only [hex0, Bool.false_eq_true, ↓reduceIte]
          exact ⟨hrlBase_pos, hrlBase_le⟩
    · simp only [hcpos, Bool.false_eq_true, ↓reduceIte]
      exact ⟨hrlBase_pos, hrlBase_le⟩
  -- 4. Upper bound `ruHi`:
  have h3vs_hi : 3 * v * (s₀ + s₁) ≤
      (DInterval.mulNat 3 (DInterval.mul (ptDI st.vI.hi) (DInterval.add st.s0uI st.s1uI))).hi.toReal := by
    have hm := (DInterval.mem_mulNat 3 (DInterval.mem_mul (ptDI_mem_self st.vI.hi)
      (DInterval.mem_add hst.s0u_m hst.s1u_m))).2
    have hvs : v * (s₀ + s₁) ≤ st.vI.hi.toReal * (s0u + s1u) :=
      mul_le_mul hst.v_m.2 (by linarith [hst.hs₀.2, hst.hs₁.2])
        (by linarith [hst.s0l0, hst.s1l0, hst.hs₀.1, hst.hs₁.1]) (hst.v_lo_pos.le.trans hst.v_ord)
    simpa [mul_assoc] using (mul_le_mul_of_nonneg_left hvs (by norm_num)).trans hm
  set numRu := SInt.add (SInt.add mh.v1m2vI.hi
    (DInterval.mulNat 3 (DInterval.mul (ptDI st.vI.hi) (DInterval.add st.s0uI st.s1uI))).hi) linRhoHi
  have hnumRu_ge : thirdAbsoluteMoment P * (signScaleH P) ^ 3 ≤ numRu.toReal := by
    dsimp [numRu]; simp only [SInt.toReal_add]
    linarith [hmh.v1m2v_m.2, h3vs_hi, hlin_ub', hrho_eq]
  have hnumRu_pos : 0 < numRu.toReal :=
    (mul_pos hP.thirdAbsoluteMoment_pos hh3_pos).trans_le hnumRu_ge
  have hhl3_pos : 0 < (DInterval.pow st.hlPt 3).lo.toReal := by
    have := (SInt.blt_iff _ _).mp hhl3_pos_b; rwa [SInt.toReal_zero] at this
  have hruHi_ge : thirdAbsoluteMoment P ≤
      (divIccPosDI (ptDI numRu) (ptDI (DInterval.pow st.hlPt 3).lo)).hi.toReal := by
    have hm := (mem_divIccPosDI (denI := ptDI (DInterval.pow st.hlPt 3).lo)
      ((DInterval.posGuard_iff _).mpr hhl3_pos)
      (ptDI_mem_self numRu) (ptDI_mem_self (DInterval.pow st.hlPt 3).lo)).2
    have hd1 : thirdAbsoluteMoment P ≤ numRu.toReal / (signScaleH P) ^ 3 :=
      (le_div_iff₀ hh3_pos).mpr hnumRu_ge
    have hd2 : numRu.toReal / (signScaleH P) ^ 3 ≤ numRu.toReal / (DInterval.pow st.hlPt 3).lo.toReal :=
      div_le_div_of_nonneg_left hnumRu_pos.le hhl3_pos hh3_m.1
    exact hd1.trans (hd2.trans hm)
  refine ⟨hrl_final.1, hrl_final.2, hruHi_ge, ?_, ?_⟩
  · rw [SInt.toReal_min]; exact le_min hruHi_ge (hst.ρ_le.trans hst.rcap_m.2)
  · rw [SInt.toReal_min]; exact (min_le_right _ _).trans hst.rcap_hi_75

theorem evalGammaBoundsFromDual5To9DI_sound {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : Nat} {p_l p_u s0l s0u s1l s1u r_cap a₀ a₁ : ℝ} {st : RefineState5To9} {mh : MuHalfplanesDI}
    {ruCHi gLoAbs gHiAbs : SInt} {lpGamLo lpGamHi : URat × URat} {gI : DInterval}
    (hst : ValidRefineState5To9 P n p_l p_u s0l s0u s1l s1u r_cap a₀ a₁ st)
    (hmh : ValidMuHalfplanes5To9 P p_l p_u a₀ a₁ st.hasDcap mh)
    (hru_le : thirdAbsoluteMoment P ≤ ruCHi.toReal)
    (h : evalGammaBoundsFromDual5To9DI st.plI st.puI st.vI
      st.s0lI st.s0uI st.s1lI st.s1uI st.hlPt st.huPt ruCHi
      st.hasDcap mh lpGamLo lpGamHi = some (gI, gLoAbs, gHiAbs)) :
    gI.mem (thirdSignedMoment P) ∧
      gLoAbs.toReal ≤ |thirdSignedMoment P| ∧
      |thirdSignedMoment P| ≤ gHiAbs.toReal := by
  unfold evalGammaBoundsFromDual5To9DI at h
  obtain ⟨hg_top, h⟩ := guard_cond_eq_some h
  obtain ⟨linGamHi, hlin_hi, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨negLinGamLo, hlin_lo, h⟩ := Option.bind_eq_some_iff.mp h
  simp only [forceHighDI_eq, forceHighSInt_eq, Option.some.injEq, Prod.mk.injEq] at h
  rcases h with ⟨hgI_eq, hgLA_eq, hgHA_eq⟩
  subst hgI_eq; subst hgLA_eq; subst hgHA_eq
  simp only [Bool.and_eq_true] at hg_top
  rcases hg_top with ⟨hhl3_pos_b, _⟩
  set p := (P (Ioi (0 : ℝ)) : ℝ)
  set q := 1 - p
  set v := p * q
  set s₀ := ∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P
  set s₁ := ∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P
  set μ₀ := ∫ x : ℝ, x ^ 3 ∂Mixture.negativeSignNoise P
  set μ₁ := ∫ x : ℝ, x ^ 3 ∂Mixture.positiveSignNoise P
  set p_m := (p_l + p_u) / 2
  set q_m := 1 - p_m
  set ep := (p_u - p_l) / 2
  have hvp_m := vp1m2pBounds5To9DI_sound hst.pl0 hst.pu1 hst.pl_m hst.pu_m hst.hp
  have hep0 : 0 ≤ ep := by dsimp [ep]; linarith [hst.hp.1.trans hst.hp.2]
  have hp_dev : |p - p_m| ≤ ep := abs_le.mpr ⟨by dsimp [p_m, ep]; linarith [hst.hp.1], by dsimp [p_m, ep]; linarith [hst.hp.2]⟩
  have hlin_ub := evalRect2dDualHi5To9DI_sound hlin_hi hmh.mu0_m hmh.mu1_m
    hmh.a1_hp_m hmh.b1_hp_m hmh.rhs1_ok hmh.a2_hp_m hmh.b2_hp_m hmh.rhs2_ok
    hmh.qm_m hmh.pm_m hep0 hmh.ep_m.2
  have hlin_ub' : q * μ₀ + p * μ₁ ≤ linGamHi.toReal := by
    have hid : q * μ₀ + p * μ₁ = q_m * μ₀ + p_m * μ₁ + (-(p - p_m)) * (μ₀ + (-1) * μ₁) := by
      dsimp [q, q_m]; ring
    have htri : (-(p - p_m)) * (μ₀ + (-1) * μ₁) ≤ ep * |μ₀ + (-1) * μ₁| := by
      have h1 := le_abs_self ((-(p - p_m)) * (μ₀ + (-1) * μ₁))
      rw [abs_mul, abs_neg] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right hp_dev (abs_nonneg _))
    simp only [Bool.false_eq_true, ↓reduceIte] at hlin_ub
    dsimp only [q_m, p_m, μ₀, μ₁] at hid htri
    linarith [hid, htri, hlin_ub]
  have hlin_lb := evalRect2dDualHi5To9DI_sound hlin_lo hmh.mu0_m hmh.mu1_m
    hmh.a1_hp_m hmh.b1_hp_m hmh.rhs1_ok hmh.a2_hp_m hmh.b2_hp_m hmh.rhs2_ok
    (DInterval.mem_neg hmh.qm_m) (DInterval.mem_neg hmh.pm_m) hep0 hmh.ep_m.2
  have hlin_lb' : (SInt.negate negLinGamLo).toReal ≤ q * μ₀ + p * μ₁ := by
    rw [SInt.toReal_negate]
    have hid : -(q * μ₀ + p * μ₁) = (-q_m) * μ₀ + (-p_m) * μ₁ + (p - p_m) * (μ₀ + (-1) * μ₁) := by
      dsimp [q, q_m]; ring
    have htri : (p - p_m) * (μ₀ + (-1) * μ₁) ≤ ep * |μ₀ + (-1) * μ₁| := by
      have h1 := le_abs_self ((p - p_m) * (μ₀ + (-1) * μ₁))
      rw [abs_mul] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right hp_dev (abs_nonneg _))
    simp only [Bool.false_eq_true, ↓reduceIte] at hlin_lb
    dsimp only [q_m, p_m, μ₀, μ₁] at hid htri
    linarith [hid, htri, hlin_lb]
  have hgam_eq := gamma_mul_signScaleH_cube_eq hP
  dsimp only at hgam_eq
  have hv_nn : 0 ≤ v := mul_nonneg (hst.pl0.trans hst.hp.1) (by dsimp [q]; linarith [hst.hp.2, hst.pu1])
  have hs00 : 0 ≤ s₀ := hst.s0l0.trans hst.hs₀.1
  have hs10 : 0 ≤ s₁ := hst.s1l0.trans hst.hs₁.1
  have hvs_lo : (DInterval.mulNat 3 (DInterval.sub (DInterval.mul (ptDI st.vI.lo) st.s1lI)
      (DInterval.mul (ptDI st.vI.hi) st.s0uI))).lo.toReal ≤ 3 * v * (s₁ - s₀) := by
    have hm := (DInterval.mem_mulNat 3 (DInterval.mem_sub
      (DInterval.mem_mul (ptDI_mem_self st.vI.lo) hst.s1l_m)
      (DInterval.mem_mul (ptDI_mem_self st.vI.hi) hst.s0u_m))).1
    have h1 : st.vI.lo.toReal * s1l ≤ v * s₁ :=
      mul_le_mul hst.v_m.1 hst.hs₁.1 hst.s1l0 hv_nn
    have h2 : v * s₀ ≤ st.vI.hi.toReal * s0u :=
      mul_le_mul hst.v_m.2 hst.hs₀.2 hs00 (hv_nn.trans hst.v_m.2)
    have hsub : st.vI.lo.toReal * s1l - st.vI.hi.toReal * s0u ≤ v * (s₁ - s₀) := by linarith
    simpa [mul_assoc] using hm.trans (mul_le_mul_of_nonneg_left hsub (by norm_num))
  have hvs_hi : 3 * v * (s₁ - s₀) ≤
      (DInterval.mulNat 3 (DInterval.sub (DInterval.mul (ptDI st.vI.hi) st.s1uI)
        (DInterval.mul (ptDI st.vI.lo) st.s0lI))).hi.toReal := by
    have hm := (DInterval.mem_mulNat 3 (DInterval.mem_sub
      (DInterval.mem_mul (ptDI_mem_self st.vI.hi) hst.s1u_m)
      (DInterval.mem_mul (ptDI_mem_self st.vI.lo) hst.s0l_m))).2
    have h1 : v * s₁ ≤ st.vI.hi.toReal * s1u :=
      mul_le_mul hst.v_m.2 hst.hs₁.2 hs10 (hv_nn.trans hst.v_m.2)
    have h2 : st.vI.lo.toReal * s0l ≤ v * s₀ :=
      mul_le_mul hst.v_m.1 hst.hs₀.1 hst.s0l0 hv_nn
    have hsub : v * (s₁ - s₀) ≤ st.vI.hi.toReal * s1u - st.vI.lo.toReal * s0l := by linarith
    simpa [mul_assoc] using (mul_le_mul_of_nonneg_left hsub (by norm_num)).trans hm
  have hhl_m : st.hlPt.mem st.hlPt.lo.toReal := ⟨le_rfl, by rw [hst.hl_eq]⟩
  have hhu_m : st.huPt.mem st.huPt.hi.toReal := ⟨by rw [hst.hu_eq], le_rfl⟩
  set h3I : DInterval := ⟨(DInterval.pow st.hlPt 3).lo, (DInterval.pow st.huPt 3).hi⟩
  have hh3_m : h3I.mem ((signScaleH P) ^ 3) :=
    ⟨(DInterval.mem_pow hhl_m 3).1.trans (pow_le_pow_left₀ hst.hl_pos.le hst.h_in.1 3),
     (pow_le_pow_left₀ (signScaleH_pos hP).le hst.h_in.2 3).trans (DInterval.mem_pow hhu_m 3).2⟩
  set numGamI : DInterval := ⟨SInt.add (SInt.add (vp1m2pBounds5To9DI st.plI st.puI).lo
      (DInterval.mulNat 3 (DInterval.sub (DInterval.mul (ptDI st.vI.lo) st.s1lI)
        (DInterval.mul (ptDI st.vI.hi) st.s0uI))).lo) (SInt.negate negLinGamLo),
      SInt.add (SInt.add (vp1m2pBounds5To9DI st.plI st.puI).hi
        (DInterval.mulNat 3 (DInterval.sub (DInterval.mul (ptDI st.vI.hi) st.s1uI)
          (DInterval.mul (ptDI st.vI.lo) st.s0lI))).hi) linGamHi⟩
  have hnum_m : numGamI.mem (thirdSignedMoment P * (signScaleH P) ^ 3) := by
    rw [hgam_eq]
    have hv_id : v * (1 - 2 * p) = p * (1 - p) * (1 - 2 * p) := rfl
    refine ⟨?_, ?_⟩
    · dsimp [numGamI]; simp only [SInt.toReal_add]; linarith [hvp_m.1, hvs_lo, hlin_lb', hv_id]
    · dsimp [numGamI]; simp only [SInt.toReal_add]; linarith [hvp_m.2, hvs_hi, hlin_ub', hv_id]
  have hgQ_m := mem_divIccPosDI (denI := h3I) hhl3_pos_b hnum_m hh3_m
  rw [mul_div_cancel_right₀ _ (pow_pos (signScaleH_pos hP) 3).ne'] at hgQ_m
  have hg_abs := abs_le.mp ((abs_thirdSignedMoment_le_thirdAbsoluteMoment P).trans hru_le)
  set gl := SInt.max (SInt.negate ruCHi) (divIccPosDI numGamI h3I).lo
  set gu := SInt.min ruCHi (divIccPosDI numGamI h3I).hi
  have hgl_le : gl.toReal ≤ thirdSignedMoment P := by
    dsimp [gl]; rw [SInt.toReal_max, SInt.toReal_negate]; exact max_le hg_abs.1 hgQ_m.1
  have hgu_ge : thirdSignedMoment P ≤ gu.toReal := by
    dsimp [gu]; rw [SInt.toReal_min]; exact le_min hg_abs.2 hgQ_m.2
  refine ⟨⟨hgl_le, hgu_ge⟩, ?_, ?_⟩
  · by_cases hgl_nn : (!gl.neg) = true
    · simp only [hgl_nn, ↓reduceIte]
      have h0 : 0 ≤ gl.toReal := by rw [sint_toReal_of_neg_false hgl_nn]; positivity
      exact hgl_le.trans (le_abs_self _)
    · simp only [hgl_nn, Bool.false_eq_true, ↓reduceIte]
      by_cases hgu_n : gu.neg = true
      · simp only [hgu_n, ↓reduceIte, SInt.toReal_negate]
        exact (neg_le_neg hgu_ge).trans (neg_le_abs _)
      · simp only [hgu_n, Bool.false_eq_true, ↓reduceIte, SInt.toReal_zero]
        exact abs_nonneg _
  · rw [SInt.toReal_max, sint_toReal_abs_eq, sint_toReal_abs_eq]
    exact abs_le_max_abs_endpoints ⟨hgl_le, hgu_ge⟩

theorem verifyOneRefineStep5To9DI_sound {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : Nat} (hn5 : 5 ≤ n) (hn9 : n ≤ 9) {H : ℝ}
    {p_l p_u s0l s0u s1l s1u r_cap a₀ a₁ : ℝ}
    {st st' : RefineState5To9} {step : RefineStepSpec}
    (hmax : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n)
    (hc : optimalConstant n ∈ Icc (4097 / 10000 : ℝ) (501 / 1000))
    (hsupp_step : StepSupportAtN P n)
    (hρ_top : thirdAbsoluteMoment P ≤ if n = 5 then (6 / 5 : ℝ) else (237 / 200 : ℝ))
    (hst : ValidRefineState5To9 P n p_l p_u s0l s0u s1l s1u r_cap a₀ a₁ st)
    (h : verifyOneRefineStep5To9DI n st step = some st') :
    ValidRefineState5To9 P n p_l p_u s0l s0u s1l s1u r_cap a₀ a₁ st' := by
  unfold verifyOneRefineStep5To9DI at h
  obtain ⟨mh, hmh_eq, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨rlLo, ruHi, ruCHi⟩, hrho_eq, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨hru_ge_rl, h⟩ := guard_cond_eq_some h
  obtain ⟨⟨gI, gLoAbs, gHiAbs⟩, hgam_eq, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨rNew, iHighHi⟩, hsel_eq, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨hoNew_g, h⟩ := guard_cond_eq_some h
  obtain ⟨⟨a0L1, a0U1, a1L1, a1U1, dLb1⟩, hab_eq, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨kfHi, sfHi, m4Hi⟩, hkf_eq, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨bI, hb_eq, h⟩ := Option.bind_eq_some_iff.mp h
  have hmh := computeMuBoxAndHalfplanes5To9DI_sound hP hst hmh_eq
  obtain ⟨hrl_pos, hrl_le, _, hruC_le, hruC_75⟩ := evalRhoBoundsFromDual5To9DI_sound hP hst hmh hrho_eq
  obtain ⟨hg_m, hgLA_le, hgHA_le⟩ := evalGammaBoundsFromDual5To9DI_sound hP hst hmh hruC_le hgam_eq
  obtain ⟨hrNew_v, hrNew_lo, hrNew_hi, hsupp_new, hiHigh_le⟩ :=
    selectRAndIhigh5To9DI_sound hP hn5 hn9 hsel_eq hsupp_step hρ_top hrl_le hruC_le hgHA_le
  -- Outward bounds under `rNew`:
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hoNew_g
  rcases hoNew_g with ⟨ho0_nb, ho1_nb⟩
  set o0uNew := (DInterval.sub (DInterval.mul st.huPt (DInterval.ofURat rNew)) st.plI).hi
  set o1uNew := (DInterval.sub (DInterval.mul st.huPt (DInterval.ofURat rNew)) st.qlI).hi
  have ho0_nn : 0 ≤ o0uNew.toReal := by
    by_contra hlt; apply Bool.eq_false_iff.mp ho0_nb
    exact (SInt.blt_iff _ _).mpr (by rw [SInt.toReal_zero]; exact not_le.mp hlt)
  have ho1_nn : 0 ≤ o1uNew.toReal := by
    by_contra hlt; apply Bool.eq_false_iff.mp ho1_nb
    exact (SInt.blt_iff _ _).mpr (by rw [SInt.toReal_zero]; exact not_le.mp hlt)
  have hhu_m : st.huPt.mem st.huPt.hi.toReal := ⟨by rw [hst.hu_eq], le_rfl⟩
  obtain ⟨_, _, hout0, hout1⟩ := signNoise_outward_bounds_of_ae_abs_le hP hsupp_new
  have ho0_ae : ∀ᵐ u ∂Mixture.negativeSignNoise P, -max 0 o0uNew.toReal ≤ u := by
    have hge : max 0 (signScaleH P * rNew.toReal - (P (Ioi (0 : ℝ)) : ℝ)) ≤ max 0 o0uNew.toReal := by
      refine max_le_max le_rfl ?_
      have hm := (DInterval.mem_sub (DInterval.mem_mul hhu_m (DInterval.mem_ofURat hrNew_v)) hst.pl_m).2
      have hhr := mul_le_mul_of_nonneg_right hst.h_in.2 rNew.toReal_nonneg
      linarith [hst.hp.1, hhr, hm]
    exact hout0.mono fun u hu => (neg_le_neg hge).trans hu
  have ho1_ae : ∀ᵐ u ∂Mixture.positiveSignNoise P, u ≤ max 0 o1uNew.toReal := by
    have hge : max 0 (signScaleH P * rNew.toReal - (1 - (P (Ioi (0 : ℝ)) : ℝ))) ≤ max 0 o1uNew.toReal := by
      refine max_le_max le_rfl ?_
      have hm := (DInterval.mem_sub (DInterval.mem_mul hhu_m (DInterval.mem_ofURat hrNew_v)) hst.ql_m).2
      have hhr := mul_le_mul_of_nonneg_right hst.h_in.2 rNew.toReal_nonneg
      linarith [hst.hp.2, hhr, hm]
    exact hout1.mono fun u hu => hu.trans hge
  -- Soundness of `rectBefore`:
  have hab_s : a0L1.valid = true ∧ a0U1.valid = true ∧ a1L1.valid = true ∧ a1U1.valid = true ∧
      dLb1.valid = true ∧ a₀ ∈ Icc a0L1.toReal a0U1.toReal ∧ a₁ ∈ Icc a1L1.toReal a1U1.toReal ∧
      dLb1.toReal ≤ supportGapDefect P := by
    cases hrb : step.rectBefore with
    | none =>
      rw [hrb] at hab_eq
      have heq := (Option.some.inj hab_eq).symm
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl, rfl, rfl, rfl⟩
      exact ⟨hst.a0Min_v, hst.a0Max_v, hst.a1Min_v, hst.a1Max_v, hst.dLb_v,
        hst.a0_in, hst.a1_in, hst.dLb_le⟩
    | some rb =>
      rw [hrb] at hab_eq; dsimp only at hab_eq
      by_cases hrt1 : checkRect2dTree5To9DI rb.tree st.plI st.puI st.vI st.qlI st.quI
          st.s0lI st.s0uI st.s1lI st.s1uI o0uNew o1uNew st.rcapI st.hasDcap st.dcapHi
          st.a0MinU st.a0MaxU st.a1MinU st.a1MaxU
          rb.na0L rb.na0U rb.na1L rb.na1U rb.ndlbU = true
      · simp only [hrt1, ↓reduceIte, Option.some.injEq] at hab_eq
        have heq := hab_eq.symm
        simp only [Prod.mk.injEq] at heq
        rcases heq with ⟨rfl, rfl, rfl, rfl, rfl⟩
        obtain ⟨hv1, hv2, hv3, hv4, hv5, ha0_1, ha1_1, hdlb_1⟩ :=
          checkRect2dTree5To9DI_sound hP hrt1 hst.unit_pl hst.unit_pu
            hst.pl0 hst.pu1 hst.pl_pos hst.ql_pos hst.pl_m hst.pu_m hst.ql_m hst.qu_m
            hst.v_lo_pos.le hst.v_ord hst.v_m hst.hp
            hst.s0l0 hst.s0l_m hst.s0u_m hst.hs₀ hst.s1l0 hst.s1l_m hst.s1u_m hst.hs₁
            hst.rcap_m hst.ρ_le ho0_ae ho1_ae hst.b0 hst.b1
            (fun hd => (hst.dcap_ok hd).2) hst.sc_def
            hst.a0Min_v hst.a0Max_v hst.a1Min_v hst.a1Max_v hst.a0_in hst.a1_in
        refine ⟨hv1, hv2, hv3, hv4, ?_, ha0_1, ha1_1, ?_⟩
        · by_cases hlt : URat.ltVal st.dLbU rb.ndlbU = true
          · simp only [hlt, ↓reduceIte]; exact hv5
          · simp only [hlt, Bool.false_eq_true, ↓reduceIte]; exact hst.dLb_v
        · by_cases hlt : URat.ltVal st.dLbU rb.ndlbU = true
          · simp only [hlt, ↓reduceIte]; exact hdlb_1
          · simp only [hlt, Bool.false_eq_true, ↓reduceIte]; exact hst.dLb_le
      · simp only [hrt1, Bool.false_eq_true, ↓reduceIte] at hab_eq
        cases hab_eq
  rcases hab_s with ⟨ha0L1_v, ha0U1_v, ha1L1_v, ha1U1_v, hdLb1_v, ha0_1, ha1_1, hdLb1_le⟩
  obtain ⟨hsf_nn, hm4_le, hE_le⟩ :=
    cellKFsF5To9DI_sound hP hn5 hn9 H hkf_eq hsupp_new hrNew_hi hruC_le hruC_75 hgLA_le hgHA_le hiHigh_le
  have hb_m := betaBounds5To9DI_sound hP hb_eq hst.pl0 hst.pu1 hst.pl_m hst.pu_m hst.ql_m hst.qu_m
    hst.v_m hst.hp hst.s0l0 hst.s0l_m hst.s0u_m hst.hs₀ hst.s1l0 hst.s1l_m hst.s1u_m hst.hs₁
  -- Soundness of `(hasD2, dcap2)`:
  set pairD : Bool × SInt :=
    match rawCapBoxWithJ5To9DI n rlLo ruCHi bI gI rNew kfHi sfHi m4Hi (DInterval.ofURat dLb1).lo with
    | none => (st.hasDcap, st.dcapHi)
    | some cand =>
      if !cand.neg then (true, if st.hasDcap then SInt.min st.dcapHi cand else cand)
      else (st.hasDcap, st.dcapHi)
  have hd2_ok : pairD.1 = true → 0 ≤ pairD.2.toReal ∧ supportGapDefect P ≤ pairD.2.toReal := by
    dsimp only [pairD]
    cases hraw : rawCapBoxWithJ5To9DI n rlLo ruCHi bI gI rNew kfHi sfHi m4Hi (DInterval.ofURat dLb1).lo with
    | none => exact hst.dcap_ok
    | some cand =>
      dsimp only
      by_cases hc_nn : (!cand.neg) = true
      · simp only [hc_nn, ↓reduceIte]
        intro _
        have hcand_nn : 0 ≤ cand.toReal := by rw [sint_toReal_of_neg_false hc_nn]; positivity
        have hcand_le := rawCapBoxWithJ5To9DI_sound hP hraw hmax hsupp_new hrNew_lo
          hrl_pos ⟨hrl_le, hruC_le⟩ (hruC_75.trans (by norm_num)) hb_m hg_m
          ((DInterval.mem_ofURat hdLb1_v).1.trans hdLb1_le) hsf_nn hm4_le hE_le hc
        cases hhd : st.hasDcap
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨hcand_nn, hcand_le⟩
        · simp only [↓reduceIte, SInt.toReal_min]
          obtain ⟨hd0, hd_le⟩ := hst.dcap_ok hhd
          exact ⟨le_min hd0 hcand_nn, le_min hd_le hcand_le⟩
      · simp only [hc_nn, Bool.false_eq_true, ↓reduceIte]
        exact hst.dcap_ok
  -- Soundness of `rectAfter`:
  cases hra : step.rectAfter with
  | none =>
    rw [hra] at h
    change some { st with
      a0MinU := a0L1, a0MaxU := a0U1, a1MinU := a1L1, a1MaxU := a1U1,
      rUrat := rNew, hasDcap := pairD.1, dcapHi := pairD.2, dLbU := dLb1 } = some st' at h
    injection h with heq; subst heq
    exact { hst with
      a0Min_v := ha0L1_v, a0Max_v := ha0U1_v, a1Min_v := ha1L1_v, a1Max_v := ha1U1_v,
      a0_in := ha0_1, a1_in := ha1_1,
      r_v := hrNew_v, r_lo := hrNew_lo, r_hi := hrNew_hi, supp := hsupp_new,
      dcap_ok := hd2_ok, dLb_v := hdLb1_v, dLb_le := hdLb1_le }
  | some ra =>
    rw [hra] at h
    change (if checkRect2dTree5To9DI ra.tree st.plI st.puI st.vI st.qlI st.quI
        st.s0lI st.s0uI st.s1lI st.s1uI o0uNew o1uNew st.rcapI pairD.1 pairD.2
        a0L1 a0U1 a1L1 a1U1 ra.na0L ra.na0U ra.na1L ra.na1U ra.ndlbU then
      let d2 := if URat.ltVal dLb1 ra.ndlbU then ra.ndlbU else dLb1
      some { st with
        a0MinU := ra.na0L, a0MaxU := ra.na0U, a1MinU := ra.na1L, a1MaxU := ra.na1U,
        rUrat := rNew, hasDcap := pairD.1, dcapHi := pairD.2, dLbU := d2 }
      else none) = some st' at h
    by_cases hrt2 : checkRect2dTree5To9DI ra.tree st.plI st.puI st.vI st.qlI st.quI
        st.s0lI st.s0uI st.s1lI st.s1uI o0uNew o1uNew st.rcapI pairD.1 pairD.2
        a0L1 a0U1 a1L1 a1U1 ra.na0L ra.na0U ra.na1L ra.na1U ra.ndlbU = true
    · simp only [hrt2, ↓reduceIte, Option.some.injEq] at h
      subst h
      obtain ⟨hv1, hv2, hv3, hv4, hv5, ha0_2, ha1_2, hdlb_2⟩ :=
        checkRect2dTree5To9DI_sound hP hrt2 hst.unit_pl hst.unit_pu
          hst.pl0 hst.pu1 hst.pl_pos hst.ql_pos hst.pl_m hst.pu_m hst.ql_m hst.qu_m
          hst.v_lo_pos.le hst.v_ord hst.v_m hst.hp
          hst.s0l0 hst.s0l_m hst.s0u_m hst.hs₀ hst.s1l0 hst.s1l_m hst.s1u_m hst.hs₁
          hst.rcap_m hst.ρ_le ho0_ae ho1_ae hst.b0 hst.b1
          (fun hd => (hd2_ok hd).2) hst.sc_def
          ha0L1_v ha0U1_v ha1L1_v ha1U1_v ha0_1 ha1_1
      refine { hst with
        a0Min_v := hv1, a0Max_v := hv2, a1Min_v := hv3, a1Max_v := hv4,
        a0_in := ha0_2, a1_in := ha1_2,
        r_v := hrNew_v, r_lo := hrNew_lo, r_hi := hrNew_hi, supp := hsupp_new,
        dcap_ok := hd2_ok,
        dLb_v := ?_,
        dLb_le := ?_ }
      · dsimp only
        by_cases hlt : URat.ltVal dLb1 ra.ndlbU = true
        · simp only [hlt, ↓reduceIte]; exact hv5
        · simp only [hlt, Bool.false_eq_true, ↓reduceIte]; exact hdLb1_v
      · dsimp only
        by_cases hlt : URat.ltVal dLb1 ra.ndlbU = true
        · simp only [hlt, ↓reduceIte]; exact hdlb_2
        · simp only [hlt, Bool.false_eq_true, ↓reduceIte]; exact hdLb1_le
    · simp only [hrt2, Bool.false_eq_true, ↓reduceIte] at h
      cases h

theorem verifyRefineSteps5To9DI_sound {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : Nat} (hn5 : 5 ≤ n) (hn9 : n ≤ 9) {H : ℝ}
    {plU puU s0lU s0uU s1lU s1uU rcapU : URat}
    {steps : List RefineStepSpec} {st : RefineState5To9}
    (hmax : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n)
    (hc : optimalConstant n ∈ Icc (4097 / 10000 : ℝ) (501 / 1000))
    (hsupp_step : StepSupportAtN P n)
    (hrcap_top : rcapU.toReal ≤ if n = 5 then (6 / 5 : ℝ) else (237 / 200 : ℝ))
    (hρ_le : thirdAbsoluteMoment P ≤ rcapU.toReal)
    (hp : (P (Ioi (0 : ℝ)) : ℝ) ∈ Icc plU.toReal puU.toReal)
    (hs₀ : (∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P) ∈ Icc s0lU.toReal s0uU.toReal)
    (hs₁ : (∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P) ∈ Icc s1lU.toReal s1uU.toReal)
    (h : verifyRefineSteps5To9DI n plU puU s0lU s0uU s1lU s1uU rcapU steps = some st) :
    ∃ a₀ a₁ : ℝ,
      ValidRefineState5To9 P n plU.toReal puU.toReal s0lU.toReal s0uU.toReal
        s1lU.toReal s1uU.toReal rcapU.toReal a₀ a₁ st := by
  unfold verifyRefineSteps5To9DI at h
  obtain ⟨hg_val, h⟩ := guard_cond_eq_some h
  obtain ⟨hg_pos, h⟩ := guard_cond_eq_some h
  obtain ⟨hg_h2, h⟩ := guard_cond_eq_some h
  obtain ⟨sqLo, hsqLo_eq, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨sqHi, hsqHi_eq, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨hhl_pg, h⟩ := guard_cond_eq_some h
  dsimp only at h
  rw [RefineState5To9.force_eq] at h
  simp only [Bool.and_eq_true] at hg_val hg_pos hg_h2
  rcases hg_val with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hpl_v, hpu_v⟩, hs0l_v⟩, hs0u_v⟩, hs1l_v⟩, hs1u_v⟩, hrcap_v⟩, hpl_pu⟩, hpu_1⟩, hs0_ord⟩, hs1_ord⟩
  rcases hg_pos with ⟨⟨hpl_pg, hql_pg⟩, hv_pg⟩
  rcases hg_h2 with ⟨hh2_pos_b, _⟩
  obtain ⟨a₀, ha₀_p, a₁, ha₁_q, hb0, hb1, hhp_all, hsc_all⟩ :=
    hP.exists_inward_bounds_with_supportGapDefect
  refine ⟨a₀, a₁, ?_⟩
  have hpl_m := DInterval.mem_ofURat hpl_v
  have hpu_m := DInterval.mem_ofURat hpu_v
  have hs0l_m := DInterval.mem_ofURat hs0l_v
  have hs0u_m := DInterval.mem_ofURat hs0u_v
  have hs1l_m := DInterval.mem_ofURat hs1l_v
  have hs1u_m := DInterval.mem_ofURat hs1u_v
  have hrcap_m := DInterval.mem_ofURat hrcap_v
  obtain ⟨hv_m, hql_m, hqu_m, _⟩ := vBounds5To9DI_sound hpl_v hpu_v hpl_m hpu_m hp
  have hv_lo_pos : 0 < (vBounds5To9DI plU puU (DInterval.ofURat plU) (DInterval.ofURat puU)).1.lo.toReal :=
    (DInterval.posGuard_iff _).mp hv_pg
  have hv1m2v_m := vBounds5To9DI_v1m2v_sound hpl_v hpu_v hpl_m hpu_m hp hv_lo_pos.le
  have hpl_pos : 0 < plU.toReal := ((DInterval.posGuard_iff _).mp hpl_pg).trans_le hpl_m.1
  have hql_pos : 0 < 1 - puU.toReal := ((DInterval.posGuard_iff _).mp hql_pg).trans_le hql_m.1
  have hpu1 : puU.toReal ≤ 1 := by
    simpa [URat.toReal] using URat.toReal_le_of_leVal hpu_v (by decide) hpu_1
  have hpl1 : plU.toReal ≤ 1 :=
    (URat.toReal_le_of_leVal hpl_v hpu_v hpl_pu).trans hpu1
  have hpl_le_1 : URat.leVal plU ⟨1, 1⟩ = true := by
    unfold URat.leVal; rw [Nat.ble_eq]
    have hd : (0 : ℝ) < (plU.den : ℝ) := plU.den_pos_of_valid hpl_v
    have hr : (plU.num : ℝ) * 1 ≤ 1 * (plU.den : ℝ) := by
      have hdiv : (plU.num : ℝ) / (plU.den : ℝ) ≤ 1 := hpl1
      have := (div_le_one hd).mp hdiv
      linarith
    exact_mod_cast hr
  -- Bound `signScaleH P ∈ [sqLo.lo, sqHi.hi]`:
  set p := (P (Ioi (0 : ℝ)) : ℝ)
  set q := 1 - p
  obtain ⟨_, _, hhw⟩ := hP.signMass_pos_and_add_one
  have hqc : (P (Ioi (0 : ℝ))ᶜ : ℝ) = q := by dsimp [q, p]; linarith
  have hh2_eq : p * q + (q * ∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P +
      p * ∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P) = (signScaleH P) ^ 2 := by
    rw [signScaleH_sq_eq hP]
    unfold Mixture.signTotalVariance Mixture.signNoiseBudget
    rw [hqc]
  set vI := (vBounds5To9DI plU puU (DInterval.ofURat plU) (DInterval.ofURat puU)).1
  set qlI := (vBounds5To9DI plU puU (DInterval.ofURat plU) (DInterval.ofURat puU)).2.1
  set quI := (vBounds5To9DI plU puU (DInterval.ofURat plU) (DInterval.ofURat puU)).2.2
  change vI.mem (p * q) at hv_m
  change (v1m2vBounds5To9DI vI).mem (p * q * (1 - 2 * (p * q))) at hv1m2v_m
  have hqs0_lo : (DInterval.mul qlI (DInterval.ofURat s0lU)).lo.toReal ≤
      q * ∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P :=
    (DInterval.mem_mul hql_m hs0l_m).1.trans
      (mul_le_mul (by dsimp [q]; linarith [hp.2]) hs₀.1 s0lU.toReal_nonneg (by linarith [hpu1]))
  have hqs0_hi : q * ∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P ≤
      (DInterval.mul quI (DInterval.ofURat s0uU)).hi.toReal :=
    (mul_le_mul (by dsimp [q]; linarith [hp.1]) hs₀.2 (s0lU.toReal_nonneg.trans hs₀.1)
      (by linarith [hpl1])).trans (DInterval.mem_mul hqu_m hs0u_m).2
  have hps1_lo : (DInterval.mul (DInterval.ofURat plU) (DInterval.ofURat s1lU)).lo.toReal ≤
      p * ∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P :=
    (DInterval.mem_mul hpl_m hs1l_m).1.trans
      (mul_le_mul hp.1 hs₁.1 s1lU.toReal_nonneg (plU.toReal_nonneg.trans hp.1))
  have hps1_hi : p * ∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P ≤
      (DInterval.mul (DInterval.ofURat puU) (DInterval.ofURat s1uU)).hi.toReal :=
    (mul_le_mul hp.2 hs₁.2 (s1lU.toReal_nonneg.trans hs₁.1) puU.toReal_nonneg).trans
      (DInterval.mem_mul hpu_m hs1u_m).2
  set h2Lo := SInt.add vI.lo (DInterval.add (DInterval.mul qlI (DInterval.ofURat s0lU))
    (DInterval.mul (DInterval.ofURat plU) (DInterval.ofURat s1lU))).lo
  set h2Hi := SInt.add vI.hi (DInterval.add (DInterval.mul quI (DInterval.ofURat s0uU))
    (DInterval.mul (DInterval.ofURat puU) (DInterval.ofURat s1uU))).hi
  have hh2_lo_le : h2Lo.toReal ≤ (signScaleH P) ^ 2 := by
    dsimp [h2Lo, DInterval.add]; rw [SInt.toReal_add, SInt.toReal_add, ← hh2_eq]
    linarith [hv_m.1, hqs0_lo, hps1_lo]
  have hh2_hi_ge : (signScaleH P) ^ 2 ≤ h2Hi.toReal := by
    dsimp [h2Hi, DInterval.add]; rw [SInt.toReal_add, SInt.toReal_add, ← hh2_eq]
    linarith [hv_m.2, hqs0_hi, hps1_hi]
  have hsqLo_m := mem_sqrtCheckedFast5To9 hsqLo_eq (ptDI_mem_self h2Lo)
  have hsqHi_m := mem_sqrtCheckedFast5To9 hsqHi_eq (ptDI_mem_self h2Hi)
  have hh_eq_sqrt : Real.sqrt ((signScaleH P) ^ 2) = signScaleH P :=
    Real.sqrt_sq (signScaleH_pos hP).le
  have hh_in : signScaleH P ∈ Icc sqLo.lo.toReal sqHi.hi.toReal := by
    rw [← hh_eq_sqrt]
    exact ⟨hsqLo_m.1.trans (Real.sqrt_le_sqrt hh2_lo_le),
      (Real.sqrt_le_sqrt hh2_hi_ge).trans hsqHi_m.2⟩
  -- Initial `qMaxU = uratOneSubReduced plU` and `rInit`:
  obtain ⟨hqMax_v, hqMax_eq⟩ := uratOneSubReduced_spec hpl_v hpl1
  have hrcap_hi_75 : (DInterval.ofURat rcapU).hi.toReal ≤ 7 / 5 := by
    have hrc_12 : rcapU.toReal ≤ 6 / 5 := by
      refine hrcap_top.trans ?_
      split_ifs <;> norm_num
    -- `(ofURat rcapU).hi.toReal ≤ rcapU.toReal + 1 / 2^60`!
    unfold DInterval.ofURat; dsimp only
    unfold URat.toReal at hrc_12
    rw [sint_false_toReal]
    have hd_pos : (0 : ℝ) < (rcapU.den : ℝ) := rcapU.den_pos_of_valid hrcap_v
    have hdiv_le : ((Nat.div (Nat.add (Nat.sub rcapU.den 1) (Nat.mul prawitzGridScale rcapU.num)) rcapU.den : Nat) : ℝ) ≤
        ((rcapU.den : ℝ) + (prawitzGridScale : ℝ) * (rcapU.num : ℝ)) / (rcapU.den : ℝ) := by
      rw [le_div_iff₀ hd_pos]
      have hnat := Nat.div_mul_le_self (Nat.add (Nat.sub rcapU.den 1) (Nat.mul prawitzGridScale rcapU.num)) rcapU.den
      have hcast : ((Nat.div (Nat.add (Nat.sub rcapU.den 1) (Nat.mul prawitzGridScale rcapU.num)) rcapU.den * rcapU.den : ℕ) : ℝ) ≤
          (((rcapU.den - 1) + prawitzGridScale * rcapU.num : ℕ) : ℝ) := by exact_mod_cast hnat
      have hd1 : 1 ≤ rcapU.den := Nat.le_of_ble_eq_true hrcap_v
      push_cast [Nat.cast_sub hd1] at hcast
      linarith
    have hsplit : ((rcapU.den : ℝ) + (prawitzGridScale : ℝ) * (rcapU.num : ℝ)) / (rcapU.den : ℝ) / (2 : ℝ) ^ 60 =
        1 / (2 : ℝ) ^ 60 + (rcapU.num : ℝ) / (rcapU.den : ℝ) := by
      unfold prawitzGridScale; field_simp [hd_pos.ne']; ring
    have := (div_le_div_of_nonneg_right hdiv_le (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ 60)).trans_eq hsplit
    linarith
  set rInit : URat := if Nat.beq n 5 then ⟨99, 40⟩ else ⟨5, 2⟩
  have hrInit : rInit.valid = true ∧ (41 / 20 : ℝ) ≤ rInit.toReal ∧ rInit.toReal ≤ 5 / 2 ∧
      (∀ᵐ x ∂(P : Measure ℝ), |x| ≤ rInit.toReal) := by
    unfold StepSupportAtN at hsupp_step
    by_cases hn5eq : n = 5
    · subst hn5eq
      have hbt : Nat.beq 5 5 = true := by decide
      simp only [rInit, hbt, ↓reduceIte] at hsupp_step ⊢
      exact ⟨by decide, by unfold URat.toReal; norm_num, by unfold URat.toReal; norm_num,
        by simpa [URat.toReal] using hsupp_step.2.2.2⟩
    · have hbeq_f : Nat.beq n 5 = false := by
        interval_cases n <;> first | contradiction | decide
      simp only [rInit, hn5eq, hbeq_f, Bool.false_eq_true, ↓reduceIte] at hsupp_step ⊢
      exact ⟨by decide, by unfold URat.toReal; norm_num, by unfold URat.toReal; norm_num,
        by simpa [URat.toReal] using hsupp_step.2.2⟩
  obtain ⟨hσ3, hσ10⟩ := sigmaLo5To9Real_bounds
  have hst0 : ValidRefineState5To9 P n plU.toReal puU.toReal s0lU.toReal s0uU.toReal
      s1lU.toReal s1uU.toReal rcapU.toReal a₀ a₁
      ⟨DInterval.ofURat plU, DInterval.ofURat puU, vI, qlI, quI,
       DInterval.ofURat s0lU, DInterval.ofURat s0uU, DInterval.ofURat s1lU, DInterval.ofURat s1uU,
       ptDI sqLo.lo, ptDI sqHi.hi, DInterval.ofURat rcapU,
       ⟨0, 1⟩, puU, ⟨0, 1⟩, uratOneSubReduced plU, rInit, false, SInt.zero, ⟨0, 1⟩⟩ :=
    { unit_pl := ofURat_unitIntervalDI hpl_v hpl_le_1
      unit_pu := ofURat_unitIntervalDI hpu_v hpu_1
      pl0 := plU.toReal_nonneg
      pu1 := hpu1
      pl_pos := hpl_pos
      ql_pos := hql_pos
      pl_m := hpl_m
      pu_m := hpu_m
      ql_m := hql_m
      qu_m := hqu_m
      v_lo_pos := hv_lo_pos
      v_ord := hv_m.1.trans hv_m.2
      v_m := hv_m
      v1m2v_m := hv1m2v_m
      hp := hp
      s0l0 := s0lU.toReal_nonneg
      s0l_m := hs0l_m
      s0u_m := hs0u_m
      hs₀ := hs₀
      s1l0 := s1lU.toReal_nonneg
      s1l_m := hs1l_m
      s1u_m := hs1u_m
      hs₁ := hs₁
      hl_pos := (DInterval.posGuard_iff _).mp hhl_pg
      hl_eq := rfl
      hu_eq := rfl
      h_in := hh_in
      rcap_m := hrcap_m
      rcap_hi_75 := hrcap_hi_75
      ρ_le := hρ_le
      a0Min_v := by dsimp; decide
      a0Max_v := hpu_v
      a1Min_v := by dsimp; decide
      a1Max_v := hqMax_v
      a0_in := ⟨by unfold URat.toReal; norm_num; exact ha₀_p.1, ha₀_p.2.trans hp.2⟩
      a1_in := ⟨by unfold URat.toReal; norm_num; exact ha₁_q.1,
        ha₁_q.2.trans (by rw [hqMax_eq]; linarith [hp.1])⟩
      b0 := hb0
      b1 := hb1
      r_v := hrInit.1
      r_lo := hrInit.2.1
      r_hi := hrInit.2.2.1
      supp := hrInit.2.2.2
      dcap_ok := fun hc => by cases hc
      dLb_v := by dsimp; decide
      dLb_le := by unfold URat.toReal; norm_num; exact hP.supportGapDefect_nonneg
      hp_def := hhp_all hσ10
      sc_def := hsc_all (by linarith) hσ10 }
  -- Induct over `steps`:
  have hρ_top : thirdAbsoluteMoment P ≤ if n = 5 then (6 / 5 : ℝ) else (237 / 200 : ℝ) :=
    hρ_le.trans hrcap_top
  suffices hloop : ∀ (cur : RefineState5To9) (ss : List RefineStepSpec),
      ValidRefineState5To9 P n plU.toReal puU.toReal s0lU.toReal s0uU.toReal
        s1lU.toReal s1uU.toReal rcapU.toReal a₀ a₁ cur →
      verifyRefineStepsLoop5To9DI n cur ss = some st →
      ValidRefineState5To9 P n plU.toReal puU.toReal s0lU.toReal s0uU.toReal
        s1lU.toReal s1uU.toReal rcapU.toReal a₀ a₁ st from
    hloop _ steps hst0 h
  intro cur ss hcur hlp
  induction ss generalizing cur with
  | nil => injection hlp with heq; rwa [← heq]
  | cons s rest ih =>
    unfold verifyRefineStepsLoop5To9DI at hlp
    obtain ⟨nxt, h1s, hrest⟩ := Option.bind_eq_some_iff.mp hlp
    rw [RefineState5To9.force_eq] at hrest
    exact ih nxt (verifyOneRefineStep5To9DI_sound hP hn5 hn9 hmax hc hsupp_step hρ_top hcur h1s) hrest

end BerryEsseen

end
