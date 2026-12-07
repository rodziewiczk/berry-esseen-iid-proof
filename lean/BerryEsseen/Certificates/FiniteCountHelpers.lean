module

public import BerryEsseen.Certificates.FiniteCountDefs
public import BerryEsseen.Certificates.FiveGeneralCountCerts

/-!
# Interval & Algebraic Soundness Helpers for `checkFiniteCountForest` (`FiniteCountHelpers`)

Proves real soundness for the pure interval and algebraic building blocks in
`BerryEsseen.Certificates.FiniteCountDefs`:
1. Unbounded nonnegative exponential and Gaussian enclosures (`mem_expNegNonnegChecked`,
   `expHiAnyChecked_sound`, `mem_gaussPDFNonnegChecked`, `mem_gaussCDFNonnegAnyChecked`,
   `normalLowerAnyDI_sound`).
2. Shifted common-denominator 5D box representation and midpoint bisection (`uShiftToSRat_valid`,
   `uShiftToSRat_toReal`, `splitURatMidCommon_sound`, `splitBox5ShiftMid_sound`).
3. General-`n` Binomial mass and cumulative bounds (`mem_binomNTermDI`,
   `binomNMassBoundsDI_sound`, `binomNMassBoundsDI_lo_nonneg_99_100`, `binomNCumHiAux_sound`,
   `mem_binomNCdfMidAux`).
4. Signed phase-quadratic defect caps (`evalSignedConcaveQuadHiDI_sound`,
   `evalFiniteQuadSpecHiDI_sound`, `maxFiniteQuadSpecsHiDI_sound`, `quadraticCapFiniteDI_sound`).
5. Gated monotone sharp-defect lower bounds (`sharpGatesPosDI_and_sharpLowerDI_sound`,
   `applyMonoSharpCutsDI_sound`).
6. Zero-calculus allocation-contraction lower bound (`allocCoefLoDI_sound`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators

namespace BerryEsseen

private theorem ptFC_mem (s : SInt) : (⟨s, s⟩ : DInterval).mem s.toReal := ⟨le_rfl, le_rfl⟩

private theorem nat_mul_defFC (a b : Nat) : Nat.mul a b = a * b := rfl
private theorem nat_add_defFC (a b : Nat) : Nat.add a b = a + b := rfl
private theorem nat_sub_defFC (a b : Nat) : Nat.sub a b = a - b := rfl
private theorem nat_div_defFC (a b : Nat) : Nat.div a b = a / b := rfl
private theorem nat_mod_defFC (a b : Nat) : Nat.mod a b = a % b := rfl

/-! ## 1. Unbounded Nonnegative `exp(-u)`, `gaussPDFNonnegChecked`, `gaussCDFNonnegAnyChecked`, and `normalLowerAnyDI` -/

theorem mem_expNegNonnegChecked {uI out : DInterval} {u : ℝ}
    (h : expNegNonnegChecked uI = some out) (hu : uI.mem u) :
    out.mem (Real.exp (-u)) := by
  unfold expNegNonnegChecked at h
  by_cases hg : (uI.nonnegGuard && SInt.ble uI.lo uI.hi) = true
  · simp only [hg, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    set cap64 := (DInterval.ofNat 64).lo
    by_cases hle64 : SInt.ble uI.hi cap64 = true
    · simp only [hle64, ↓reduceIte] at h
      exact mem_expNeg64Checked h hu
    · simp only [hle64, Bool.false_eq_true, ↓reduceIte] at h
      set mLo := SInt.min uI.lo cap64
      cases he : expNeg64Checked ⟨mLo, mLo⟩ with
      | none => rw [he] at h; cases h
      | some eHi =>
        rw [he] at h; injection h with h'; subst h'
        have hm_mem := mem_expNeg64Checked he (ptFC_mem mLo)
        have hm_le : mLo.toReal ≤ u := by
          dsimp [mLo]; rw [SInt.toReal_min]
          exact (min_le_left _ _).trans hu.1
        refine ⟨?_, ?_⟩
        · dsimp only; rw [SInt.toReal_zero]; exact (Real.exp_pos (-u)).le
        · dsimp only
          exact (Real.exp_le_exp.mpr (neg_le_neg hm_le)).trans hm_mem.2
  · simp [hg] at h

theorem expHiAnyChecked_sound {xI : DInterval} {out : SInt} {x : ℝ}
    (h : expHiAnyChecked xI = some out) (hx : xI.mem x) :
    Real.exp x ≤ out.toReal := by
  refine (Real.exp_le_exp.mpr hx.2).trans ?_
  unfold expHiAnyChecked at h
  dsimp only at h
  cases hb : SInt.ble SInt.zero xI.hi with
  | true =>
    rw [hb] at h; simp only [↓reduceIte] at h
    cases hp : expPos64Checked ⟨xI.hi, xI.hi⟩ with
    | none => rw [hp] at h; cases h
    | some e =>
      rw [hp] at h; injection h with h'; subst h'
      exact (mem_expPos64Checked hp (ptFC_mem xI.hi)).2
  | false =>
    rw [hb] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
    set negPt : DInterval := ⟨SInt.negate xI.hi, SInt.negate xI.hi⟩
    cases hn : expNegNonnegChecked negPt with
    | none => rw [hn] at h; cases h
    | some e =>
      rw [hn] at h; injection h with h'; subst h'
      have hn_mem : negPt.mem (-xI.hi.toReal) := by
        unfold DInterval.mem; dsimp [negPt]; rw [SInt.toReal_negate]; exact ⟨le_rfl, le_rfl⟩
      have he := mem_expNegNonnegChecked hn hn_mem
      simpa only [neg_neg] using he.2

theorem mem_gaussPDFNonnegChecked {uI out : DInterval} {u : ℝ}
    (h : gaussPDFNonnegChecked uI = some out) (hu : uI.mem u) :
    out.mem (gaussianPDFReal 0 1 u) := by
  unfold gaussPDFNonnegChecked at h
  cases he : expNegNonnegChecked (DInterval.divNat (DInterval.sq uI) 2) with
  | none => rw [he] at h; cases h
  | some e =>
    rw [he] at h
    simp only [forceCountDI_eq, Option.some.injEq] at h
    subst h
    have hsq := DInterval.mem_divNat (DInterval.mem_sq hu) (by decide : 1 ≤ 2)
    have hmem_e := mem_expNegNonnegChecked he hsq
    have hmul := DInterval.mem_mul mem_phi0DI hmem_e
    have hpdf_eq :
        gaussianPDFReal 0 1 0 * Real.exp (-(u ^ 2 / ((2 : Nat) : ℝ))) = gaussianPDFReal 0 1 u := by
      rw [gaussianPDFReal_std_eq u]; congr 2; push_cast; ring
    rwa [hpdf_eq] at hmul

theorem mem_gaussCDFNonnegAnyChecked {uI out : DInterval} {u : ℝ}
    (h : gaussCDFNonnegAnyChecked uI = some out) (hu : uI.mem u) :
    out.mem (gaussianCDF u) := by
  unfold gaussCDFNonnegAnyChecked at h
  by_cases hg : (uI.nonnegGuard && SInt.ble SInt.zero uI.hi) = true
  · simp only [hg, ↓reduceIte] at h
    by_cases h72 : SInt.ble uI.hi (DInterval.ofURat ⟨7, 2⟩).hi = true
    · simp only [h72, ↓reduceIte] at h
      have h64 : gaussCDFNonnegChecked uI = some out := by
        unfold gaussCDFNonnegChecked
        simp only [hg, h72, ↓reduceIte]
        exact h
      exact mem_gaussCDFNonnegChecked h64 hu
    · simp only [h72, Bool.false_eq_true, ↓reduceIte] at h
      cases hposG : uI.posGuard with
      | false => rw [hposG] at h; cases h
      | true =>
        rw [hposG] at h; simp only [↓reduceIte] at h
        set uLoPt : DInterval := ⟨uI.lo, uI.lo⟩
        cases hpdf : gaussPDFNonnegChecked uLoPt with
        | none => rw [hpdf] at h; cases h
        | some pdfLo =>
          rw [hpdf] at h; injection h with h'; subst h'
          have hlo_pos : 0 < uI.lo.toReal := (DInterval.posGuard_iff uI).mp hposG
          have hLoPt_posG : uLoPt.posGuard = true := hposG
          have hpdf_mem := mem_gaussPDFNonnegChecked hpdf (ptFC_mem uI.lo)
          have htail_mem := DInterval.mem_divPos hLoPt_posG hpdf_mem (ptFC_mem uI.lo)
          have hsub_mem := DInterval.mem_sub (DInterval.mem_ofNat 1) htail_mem
          rw [Nat.cast_one] at hsub_mem
          refine ⟨?_, ?_⟩
          · have hmills := gaussianCDF_neg_le_mills hlo_pos
            have hneg_id := gaussianCDF_neg uI.lo.toReal
            have hcdf_lo : 1 - gaussianPDFReal 0 1 uI.lo.toReal / uI.lo.toReal ≤
                gaussianCDF uI.lo.toReal := by linarith
            exact (hsub_mem.1.trans hcdf_lo).trans (gaussianCDF_mono hu.1)
          · dsimp only
            rw [DInterval.toReal_ofNat_hi, Nat.cast_one]
            have h1 := gaussianCDF_neg u
            have h2 := gaussianCDF_nonneg (-u)
            linarith
  · simp [hg] at h

theorem normalLowerAnyDI_sound {numI denI : DInterval} {out : SInt} {num den : ℝ}
    (h : normalLowerAnyDI numI denI = some out) (hnum : numI.mem num) (hden : denI.mem den) :
    out.toReal ≤ gaussianCDF (num / Real.sqrt den) := by
  unfold normalLowerAnyDI at h
  cases hsr : DInterval.sqrtChecked denI with
  | none => rw [hsr] at h; cases h
  | some sr =>
    rw [hsr] at h; dsimp only at h
    cases hpos : sr.posGuard with
    | false => rw [hpos] at h; cases h
    | true =>
      rw [hpos] at h; simp only [↓reduceIte] at h
      have hsr_mem := DInterval.mem_sqrtChecked hsr hden
      have hsr_lo_pos : 0 < sr.lo.toReal := (DInterval.posGuard_iff sr).mp hpos
      have hsqrt_pos : 0 < Real.sqrt den := lt_of_lt_of_le hsr_lo_pos hsr_mem.1
      cases hn0 : SInt.ble SInt.zero numI.lo with
      | true =>
        rw [hn0] at h; simp only [↓reduceIte] at h
        set srHiPt : DInterval := ⟨sr.hi, sr.hi⟩
        cases hhi_p : srHiPt.posGuard with
        | false => rw [hhi_p] at h; cases h
        | true =>
          rw [hhi_p] at h; simp only [↓reduceIte] at h
          set u := DInterval.divPos ⟨numI.lo, numI.lo⟩ srHiPt
          set uLo := SInt.maxZero u.lo
          cases hc : gaussCDFNonnegAnyChecked ⟨uLo, uLo⟩ with
          | none => rw [hc] at h; cases h
          | some c =>
            rw [hc] at h; injection h with h'; subst h'
            have hn_lo_nn : 0 ≤ numI.lo.toReal := by
              have hb := (SInt.ble_iff_toReal_le SInt.zero numI.lo).mp hn0
              rwa [SInt.toReal_zero] at hb
            have hu_mem : u.mem (numI.lo.toReal / sr.hi.toReal) :=
              DInterval.mem_divPos hhi_p (ptFC_mem numI.lo) (ptFC_mem sr.hi)
            have huLo_le : uLo.toReal ≤ num / Real.sqrt den := by
              dsimp [uLo]; rw [SInt.toReal_maxZero]
              have hq1 : numI.lo.toReal / sr.hi.toReal ≤ numI.lo.toReal / Real.sqrt den :=
                div_le_div_of_nonneg_left hn_lo_nn hsqrt_pos hsr_mem.2
              have hq2 : numI.lo.toReal / Real.sqrt den ≤ num / Real.sqrt den :=
                div_le_div_of_nonneg_right hnum.1 hsqrt_pos.le
              exact max_le (div_nonneg (hn_lo_nn.trans hnum.1) hsqrt_pos.le)
                (hu_mem.1.trans (hq1.trans hq2))
            have hc_mem := mem_gaussCDFNonnegAnyChecked hc (ptFC_mem uLo)
            exact hc_mem.1.trans (gaussianCDF_mono huLo_le)
      | false =>
        rw [hn0] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
        set negLo := SInt.negate numI.lo
        set u := DInterval.divPos ⟨negLo, negLo⟩ ⟨sr.lo, sr.lo⟩
        cases hc : gaussCDFNonnegAnyChecked ⟨u.hi, u.hi⟩ with
        | none => rw [hc] at h; cases h
        | some c =>
          rw [hc] at h; injection h with h'; subst h'
          have hn_lt : numI.lo.toReal < 0 := by
            apply lt_of_not_ge; intro hge
            have hb : SInt.ble SInt.zero numI.lo = true :=
              (SInt.ble_iff_toReal_le SInt.zero numI.lo).mpr (by rwa [SInt.toReal_zero])
            rw [hb] at hn0; exact Bool.false_ne_true hn0.symm
          have hneg_pos : 0 < negLo.toReal := by
            dsimp [negLo]; rw [SInt.toReal_negate]; linarith
          have hsrLoPt_pos : (⟨sr.lo, sr.lo⟩ : DInterval).posGuard = true := hpos
          have hu_mem : u.mem (negLo.toReal / sr.lo.toReal) :=
            DInterval.mem_divPos hsrLoPt_pos (ptFC_mem negLo) (ptFC_mem sr.lo)
          have hc_mem := mem_gaussCDFNonnegAnyChecked hc (ptFC_mem u.hi)
          have hsub := DInterval.mem_sub (DInterval.mem_ofNat 1) hc_mem
          rw [Nat.cast_one] at hsub
          have harg_le : -(num / Real.sqrt den) ≤ u.hi.toReal := by
            have h1 : -num / Real.sqrt den ≤ negLo.toReal / Real.sqrt den := by
              dsimp [negLo]; rw [SInt.toReal_negate]
              exact div_le_div_of_nonneg_right (neg_le_neg hnum.1) hsqrt_pos.le
            have h2 : negLo.toReal / Real.sqrt den ≤ negLo.toReal / sr.lo.toReal :=
              div_le_div_of_nonneg_left hneg_pos.le hsr_lo_pos hsr_mem.1
            simpa only [neg_div] using h1.trans (h2.trans hu_mem.2)
          have hphi_le : gaussianCDF (-(num / Real.sqrt den)) ≤ gaussianCDF u.hi.toReal :=
            gaussianCDF_mono harg_le
          have hid : gaussianCDF (num / Real.sqrt den) =
              1 - gaussianCDF (-(num / Real.sqrt den)) := by
            simpa only [neg_neg] using gaussianCDF_neg (-(num / Real.sqrt den))
          linarith [hsub.1, hid, hphi_le]

/-! ## 2. `Box5Shift`, `uShiftToSRat`, `splitURatMidCommon`, and `splitBox5ShiftMid` -/

/-- Real membership in `b : Box5Shift` for `(p, lam, α, u, a0)`. -/
def Box5Shift.mem (b : Box5Shift) (p lam α u a0 : ℝ) : Prop :=
  p ∈ Icc b.pL.toReal b.pU.toReal ∧
  lam ∈ Icc b.lamL.toReal b.lamU.toReal ∧
  α ∈ Icc b.alL.toReal b.alU.toReal ∧
  u ∈ Icc (uShiftToSRat b.uShiftL).toReal (uShiftToSRat b.uShiftU).toReal ∧
  a0 ∈ Icc b.a0L.toReal b.a0U.toReal

/-- Structural invariants preserved across `splitBox5ShiftMid`. -/
def Box5Shift.commonValid (b : Box5Shift) : Prop :=
  b.pL.valid = true ∧ b.pU.valid = true ∧ b.pL.den = b.pU.den ∧
  b.lamL.valid = true ∧ b.lamU.valid = true ∧ b.lamL.den = b.lamU.den ∧
  b.alL.valid = true ∧ b.alU.valid = true ∧ b.alL.den = b.alU.den ∧
  b.uShiftL.valid = true ∧ b.uShiftU.valid = true ∧ b.uShiftL.den = b.uShiftU.den ∧
  b.a0L.valid = true ∧ b.a0U.valid = true ∧ b.a0L.den = b.a0U.den

theorem uShiftToSRat_valid {q : URat} (hq : q.valid = true) :
    (uShiftToSRat q).valid = true := by
  have hd1 : 1 ≤ q.den := Nat.le_of_ble_eq_true hq
  unfold uShiftToSRat SRat.valid
  dsimp only
  simp only [nat_mul_defFC]
  split_ifs <;> exact Nat.ble_eq_true_of_le (by dsimp; omega)

theorem uShiftToSRat_toReal {q : URat} (hq : q.valid = true) :
    (uShiftToSRat q).toReal = q.toReal - 1 / 2 := by
  have hd_pos : (0 : ℝ) < (q.den : ℝ) := q.den_pos_of_valid hq
  unfold uShiftToSRat SRat.toReal URat.toReal
  dsimp only
  simp only [nat_mul_defFC, nat_sub_defFC]
  by_cases hlt : Nat.blt (2 * q.num) q.den = true
  · simp only [hlt, ↓reduceIte]
    have hle_n : 2 * q.num ≤ q.den := by
      unfold Nat.blt at hlt
      exact le_of_lt (Nat.le_of_ble_eq_true hlt)
    have hcast : ((q.den - 2 * q.num : Nat) : ℝ) = (q.den : ℝ) - 2 * (q.num : ℝ) := by
      rw [Nat.cast_sub hle_n]; push_cast; ring
    rw [hcast]; push_cast
    field_simp [hd_pos.ne']
    try ring
  · simp only [hlt, Bool.false_eq_true, ↓reduceIte]
    have hge_n : q.den ≤ 2 * q.num := by
      by_contra hnot
      apply hlt
      unfold Nat.blt
      exact Nat.ble_eq_true_of_le (by omega)
    have hcast : ((2 * q.num - q.den : Nat) : ℝ) = 2 * (q.num : ℝ) - (q.den : ℝ) := by
      rw [Nat.cast_sub hge_n]; push_cast; ring
    rw [hcast]; push_cast
    field_simp [hd_pos.ne']

theorem splitURatMidCommon_sound {lo hi : URat} {x : ℝ}
    (hlo : lo.valid = true) (hhi : hi.valid = true) (hden : lo.den = hi.den)
    (hx : x ∈ Icc lo.toReal hi.toReal) :
    let ((l0, m0), (m1, r1)) := splitURatMidCommon lo hi
    l0.valid = true ∧ m0.valid = true ∧ l0.den = m0.den ∧
    m1.valid = true ∧ r1.valid = true ∧ m1.den = r1.den ∧
    l0.toReal = lo.toReal ∧ r1.toReal = hi.toReal ∧
    m0.toReal = (lo.toReal + hi.toReal) / 2 ∧ m1.toReal = (lo.toReal + hi.toReal) / 2 ∧
    (x ∈ Icc l0.toReal m0.toReal ∨ x ∈ Icc m1.toReal r1.toReal) := by
  have hd1 : 1 ≤ lo.den := Nat.le_of_ble_eq_true hlo
  have hd_pos : (0 : ℝ) < (lo.den : ℝ) := lo.den_pos_of_valid hlo
  unfold splitURatMidCommon
  simp only [nat_add_defFC, nat_mod_defFC, nat_div_defFC, nat_mul_defFC]
  by_cases heven : Nat.beq ((lo.num + hi.num) % 2) 0 = true
  · simp only [heven, ↓reduceIte]
    have hmod : (lo.num + hi.num) % 2 = 0 := Nat.eq_of_beq_eq_true heven
    have h2div : 2 * ((lo.num + hi.num) / 2) = lo.num + hi.num := by omega
    have hm_val : (⟨(lo.num + hi.num) / 2, lo.den⟩ : URat).toReal =
        (lo.toReal + hi.toReal) / 2 := by
      unfold URat.toReal
      rw [← hden]
      have hcast : (((lo.num + hi.num) / 2 : Nat) : ℝ) = ((lo.num : ℝ) + (hi.num : ℝ)) / 2 := by
        have h2r : (2 : ℝ) * (((lo.num + hi.num) / 2 : Nat) : ℝ) = (lo.num : ℝ) + (hi.num : ℝ) := by
          exact_mod_cast h2div
        linarith
      rw [hcast]
      field_simp [hd_pos.ne']
    refine ⟨hlo, hlo, trivial, hlo, hhi, hden, trivial, trivial, hm_val, hm_val, ?_⟩
    rw [hm_val]
    rcases le_total x ((lo.toReal + hi.toReal) / 2) with hL | hR
    · exact Or.inl ⟨hx.1, hL⟩
    · exact Or.inr ⟨hR, hx.2⟩
  · simp only [heven, Bool.false_eq_true, ↓reduceIte]
    have hd2_v : (Nat.ble 1 (2 * lo.den)) = true := Nat.ble_eq_true_of_le (by omega)
    have hl0_eq : (⟨2 * lo.num, 2 * lo.den⟩ : URat).toReal = lo.toReal := by
      unfold URat.toReal; push_cast; field_simp [hd_pos.ne']
    have hr1_eq : (⟨2 * hi.num, 2 * lo.den⟩ : URat).toReal = hi.toReal := by
      unfold URat.toReal; rw [← hden]; push_cast; field_simp [hd_pos.ne']
    have hm_eq : (⟨lo.num + hi.num, 2 * lo.den⟩ : URat).toReal =
        (lo.toReal + hi.toReal) / 2 := by
      unfold URat.toReal; rw [← hden]; push_cast; field_simp [hd_pos.ne']
    refine ⟨hd2_v, hd2_v, trivial, hd2_v, hd2_v, trivial, hl0_eq, hr1_eq, hm_eq, hm_eq, ?_⟩
    rw [hl0_eq, hr1_eq, hm_eq]
    rcases le_total x ((lo.toReal + hi.toReal) / 2) with hL | hR
    · exact Or.inl ⟨hx.1, hL⟩
    · exact Or.inr ⟨hR, hx.2⟩

theorem splitBox5ShiftMid_sound {b lBox rBox : Box5Shift} {axis : Nat}
    {p lam α u a0 : ℝ}
    (hcv : b.commonValid) (hmem : b.mem p lam α u a0)
    (hsplit : splitBox5ShiftMid b axis = some (lBox, rBox)) :
    lBox.commonValid ∧ rBox.commonValid ∧
    (lBox.mem p lam α u a0 ∨ rBox.mem p lam α u a0) := by
  rcases hcv with ⟨hpLv, hpUv, hpD, hlamLv, hlamUv, hlamD, halLv, halUv, halD,
    huLv, huUv, huD, ha0Lv, ha0Uv, ha0D⟩
  rcases hmem with ⟨hp, hlam, hal, hu, ha0⟩
  unfold splitBox5ShiftMid at hsplit
  match axis with
  | 0 =>
    have hs := splitURatMidCommon_sound hpLv hpUv hpD hp
    rcases hsp : splitURatMidCommon b.pL b.pU with ⟨⟨l0, m0⟩, ⟨m1, r1⟩⟩
    rw [hsp] at hsplit hs
    injection hsplit with hpair; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
    rcases hs with ⟨hl0v, hm0v, hdL, hm1v, hr1v, hdR, _, _, _, _, hor⟩
    refine ⟨⟨hl0v, hm0v, hdL, hlamLv, hlamUv, hlamD, halLv, halUv, halD,
             huLv, huUv, huD, ha0Lv, ha0Uv, ha0D⟩,
           ⟨hm1v, hr1v, hdR, hlamLv, hlamUv, hlamD, halLv, halUv, halD,
             huLv, huUv, huD, ha0Lv, ha0Uv, ha0D⟩, ?_⟩
    rcases hor with hL | hR
    · exact Or.inl ⟨hL, hlam, hal, hu, ha0⟩
    · exact Or.inr ⟨hR, hlam, hal, hu, ha0⟩
  | 1 =>
    have hs := splitURatMidCommon_sound hlamLv hlamUv hlamD hlam
    rcases hsp : splitURatMidCommon b.lamL b.lamU with ⟨⟨l0, m0⟩, ⟨m1, r1⟩⟩
    rw [hsp] at hsplit hs
    injection hsplit with hpair; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
    rcases hs with ⟨hl0v, hm0v, hdL, hm1v, hr1v, hdR, _, _, _, _, hor⟩
    refine ⟨⟨hpLv, hpUv, hpD, hl0v, hm0v, hdL, halLv, halUv, halD,
             huLv, huUv, huD, ha0Lv, ha0Uv, ha0D⟩,
           ⟨hpLv, hpUv, hpD, hm1v, hr1v, hdR, halLv, halUv, halD,
             huLv, huUv, huD, ha0Lv, ha0Uv, ha0D⟩, ?_⟩
    rcases hor with hL | hR
    · exact Or.inl ⟨hp, hL, hal, hu, ha0⟩
    · exact Or.inr ⟨hp, hR, hal, hu, ha0⟩
  | 2 =>
    have hs := splitURatMidCommon_sound halLv halUv halD hal
    rcases hsp : splitURatMidCommon b.alL b.alU with ⟨⟨l0, m0⟩, ⟨m1, r1⟩⟩
    rw [hsp] at hsplit hs
    injection hsplit with hpair; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
    rcases hs with ⟨hl0v, hm0v, hdL, hm1v, hr1v, hdR, _, _, _, _, hor⟩
    refine ⟨⟨hpLv, hpUv, hpD, hlamLv, hlamUv, hlamD, hl0v, hm0v, hdL,
             huLv, huUv, huD, ha0Lv, ha0Uv, ha0D⟩,
           ⟨hpLv, hpUv, hpD, hlamLv, hlamUv, hlamD, hm1v, hr1v, hdR,
             huLv, huUv, huD, ha0Lv, ha0Uv, ha0D⟩, ?_⟩
    rcases hor with hL | hR
    · exact Or.inl ⟨hp, hlam, hL, hu, ha0⟩
    · exact Or.inr ⟨hp, hlam, hR, hu, ha0⟩
  | 3 =>
    have hu_shift : u + 1 / 2 ∈ Icc b.uShiftL.toReal b.uShiftU.toReal := by
      rw [uShiftToSRat_toReal huLv, uShiftToSRat_toReal huUv] at hu
      exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hs := splitURatMidCommon_sound huLv huUv huD hu_shift
    rcases hsp : splitURatMidCommon b.uShiftL b.uShiftU with ⟨⟨l0, m0⟩, ⟨m1, r1⟩⟩
    rw [hsp] at hsplit hs
    injection hsplit with hpair; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
    rcases hs with ⟨hl0v, hm0v, hdL, hm1v, hr1v, hdR, _, _, _, _, hor⟩
    refine ⟨⟨hpLv, hpUv, hpD, hlamLv, hlamUv, hlamD, halLv, halUv, halD,
             hl0v, hm0v, hdL, ha0Lv, ha0Uv, ha0D⟩,
           ⟨hpLv, hpUv, hpD, hlamLv, hlamUv, hlamD, halLv, halUv, halD,
             hm1v, hr1v, hdR, ha0Lv, ha0Uv, ha0D⟩, ?_⟩
    rcases hor with hL | hR
    · refine Or.inl ⟨hp, hlam, hal, ?_, ha0⟩
      change u ∈ Icc (uShiftToSRat l0).toReal (uShiftToSRat m0).toReal
      rw [uShiftToSRat_toReal hl0v, uShiftToSRat_toReal hm0v]
      exact ⟨by linarith [hL.1], by linarith [hL.2]⟩
    · refine Or.inr ⟨hp, hlam, hal, ?_, ha0⟩
      change u ∈ Icc (uShiftToSRat m1).toReal (uShiftToSRat r1).toReal
      rw [uShiftToSRat_toReal hm1v, uShiftToSRat_toReal hr1v]
      exact ⟨by linarith [hR.1], by linarith [hR.2]⟩
  | 4 =>
    have hs := splitURatMidCommon_sound ha0Lv ha0Uv ha0D ha0
    rcases hsp : splitURatMidCommon b.a0L b.a0U with ⟨⟨l0, m0⟩, ⟨m1, r1⟩⟩
    rw [hsp] at hsplit hs
    injection hsplit with hpair; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
    rcases hs with ⟨hl0v, hm0v, hdL, hm1v, hr1v, hdR, _, _, _, _, hor⟩
    refine ⟨⟨hpLv, hpUv, hpD, hlamLv, hlamUv, hlamD, halLv, halUv, halD,
             huLv, huUv, huD, hl0v, hm0v, hdL⟩,
           ⟨hpLv, hpUv, hpD, hlamLv, hlamUv, hlamD, halLv, halUv, halD,
             huLv, huUv, huD, hm1v, hr1v, hdR⟩, ?_⟩
    rcases hor with hL | hR
    · exact Or.inl ⟨hp, hlam, hal, hu, hL⟩
    · exact Or.inr ⟨hp, hlam, hal, hu, hR⟩
  | _ + 5 => cases hsplit

/-! ## 3. General-`n` Binomial Masses and Cumulative Enclosures -/

theorem fastChoose_eq_choose (n : Nat) : ∀ j : Nat, fastChoose n j = Nat.choose n j
  | 0 => by simp [fastChoose]
  | j + 1 => by
    unfold fastChoose
    rw [fastChoose_eq_choose n j, nat_mul_defFC, nat_sub_defFC, nat_add_defFC, nat_div_defFC,
        ← Nat.choose_succ_right_eq n j]
    exact Nat.mul_div_cancel _ (Nat.succ_pos j)

theorem mem_binomNTermDI {n : Nat} {pI : DInterval} {p : ℝ} (hp : pI.mem p) (j : Nat) :
    (binomNTermDI n pI j).mem (signBinomWeight n p j) := by
  unfold binomNTermDI signBinomWeight
  rw [fastChoose_eq_choose n j]
  have h1 := DInterval.mem_sub (DInterval.mem_ofNat 1) hp
  rw [Nat.cast_one] at h1
  have hm := DInterval.mem_mulNat (Nat.choose n j)
    (DInterval.mem_mul (DInterval.mem_pow hp j) (DInterval.mem_pow h1 (n - j)))
  change (DInterval.mulNat (Nat.choose n j)
    ((pI.pow j).mul (((DInterval.ofNat 1).sub pI).pow (n - j)))).mem _
  simpa only [mul_assoc] using hm

theorem binomNMassBoundsDI_sound {n : Nat} (hn : 0 < n) {pl pu : URat} {p : ℝ} {j : Nat}
    (hpl : pl.valid = true) (hpu : pu.valid = true)
    (hpu_le : pu.toReal ≤ 1) (hp : p ∈ Icc pl.toReal pu.toReal) (hj : j ≤ n) :
    (binomNMassBoundsDI n pl pu j).1.toReal ≤ signBinomWeight n p j ∧
      signBinomWeight n p j ≤ (binomNMassBoundsDI n pl pu j).2.toReal := by
  unfold binomNMassBoundsDI
  dsimp only
  have hn_v : (Nat.ble 1 n) = true := Nat.ble_eq_true_of_le hn
  have hn_pos_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hva := mem_binomNTermDI (n := n) (DInterval.mem_ofURat hpl) j
  have hvb := mem_binomNTermDI (n := n) (DInterval.mem_ofURat hpu) j
  have hlo : (SInt.min (binomNTermDI n (DInterval.ofURat pl) j).lo
      (binomNTermDI n (DInterval.ofURat pu) j).lo).toReal ≤ signBinomWeight n p j := by
    rw [SInt.toReal_min]
    exact (min_le_min hva.1 hvb.1).trans
      (binomial_term_ge_min_endpoints hj pl.toReal_nonneg hpu_le hp)
  refine ⟨hlo, ?_⟩
  have hmode := binomial_term_le_mode_or_endpoints hn hj pl.toReal_nonneg hpu_le hp
  set hi0 := SInt.max (binomNTermDI n (DInterval.ofURat pl) j).hi
    (binomNTermDI n (DInterval.ofURat pu) j).hi
  have hmax0 : max (signBinomWeight n pl.toReal j) (signBinomWeight n pu.toReal j) ≤ hi0.toReal := by
    dsimp [hi0]; rw [SInt.toReal_max]; exact max_le_max hva.2 hvb.2
  by_cases hcond : (URat.leVal pl ⟨j, n⟩ && URat.leVal ⟨j, n⟩ pu) = true
  · simp only [hcond, ↓reduceIte]
    rw [SInt.toReal_max hi0]
    have hvm := mem_binomNTermDI (n := n) (DInterval.mem_ofURat (q := ⟨j, n⟩) hn_v) j
    have hm_eq : (⟨j, n⟩ : URat).toReal = (j : ℝ) / (n : ℝ) := rfl
    rw [hm_eq] at hvm
    split_ifs at hmode with hm_in
    · exact hmode.trans (hvm.2.trans (le_max_right _ _))
    · exact hmode.trans (hmax0.trans (le_max_left _ _))
  · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    have hnot_in : ¬ ((j : ℝ) / (n : ℝ) ∈ Icc pl.toReal pu.toReal) := by
      rintro ⟨h1, h2⟩
      apply hcond
      rw [Bool.and_eq_true]
      have hm1 : pl.num * n ≤ j * pl.den := by
        have hd := pl.den_pos_of_valid hpl
        have hmul : (pl.num : ℝ) * (n : ℝ) ≤ (j : ℝ) * (pl.den : ℝ) :=
          (div_le_div_iff₀ hd hn_pos_r).mp (by simpa [URat.toReal] using h1)
        exact_mod_cast hmul
      have hm2 : j * pu.den ≤ pu.num * n := by
        have hd := pu.den_pos_of_valid hpu
        have hmul : (j : ℝ) * (pu.den : ℝ) ≤ (pu.num : ℝ) * (n : ℝ) :=
          (div_le_div_iff₀ hn_pos_r hd).mp (by simpa [URat.toReal] using h2)
        exact_mod_cast hmul
      exact ⟨Nat.ble_eq_true_of_le hm1, Nat.ble_eq_true_of_le hm2⟩
    split_ifs at hmode with hm_in
    · exact False.elim (hnot_in hm_in)
    · exact hmode.trans hmax0

private theorem nonnegDI_powAuxFC : ∀ (fuel : Nat) {a : DInterval} (_ : NonnegDI a) (m : Nat),
    NonnegDI (DInterval.powAux fuel a m)
  | 0, _, _, _ => nonnegDI_ofNat 1
  | fuel + 1, a, ha, m => by
    unfold DInterval.powAux
    split_ifs
    · exact nonnegDI_ofNat 1
    · exact ha
    · exact nonnegDI_powAuxFC fuel (by unfold DInterval.sq; rw [ha.1, ha.2]; exact ⟨rfl, rfl⟩)
        (Nat.div m 2)
    · exact nonnegDI_mul
        (nonnegDI_powAuxFC fuel (by unfold DInterval.sq; rw [ha.1, ha.2]; exact ⟨rfl, rfl⟩)
          (Nat.div m 2)) ha

theorem binomNMassBoundsDI_lo_nonneg_99_100 (n : Nat) {pl pu : URat}
    (hpl : pl.valid = true) (hpu : pu.valid = true)
    (hpl_le : pl.toReal ≤ 99 / 100) (hpu_le : pu.toReal ≤ 99 / 100) (k : Nat) :
    0 ≤ (binomNMassBoundsDI n pl pu k).1.toReal := by
  have hterm : ∀ {q : URat}, q.valid = true → q.toReal ≤ 99 / 100 →
      0 ≤ (binomNTermDI n (DInterval.ofURat q) k).lo.toReal := by
    intro q hqv hql
    have hsub_nn := nonnegDI_one_sub_ofURat_99_100 hqv hql
    have hpow1 : NonnegDI (DInterval.pow (DInterval.ofURat q) k) :=
      nonnegDI_powAuxFC k (nonnegDI_ofURat q) k
    have hpow2 : NonnegDI (DInterval.pow (DInterval.sub (DInterval.ofNat 1) (DInterval.ofURat q))
        (Nat.sub n k)) := nonnegDI_powAuxFC (Nat.sub n k) hsub_nn (Nat.sub n k)
    have hprod := nonnegDI_mul hpow1 hpow2
    have hterm_nn : NonnegDI (binomNTermDI n (DInterval.ofURat q) k) := ⟨hprod.1, hprod.2⟩
    exact hterm_nn.lo_nonneg
  unfold binomNMassBoundsDI
  dsimp only
  rw [SInt.toReal_min]
  exact le_min (hterm hpl hpl_le) (hterm hpu hpu_le)

theorem binomNCumHiAux_sound {n : Nat} {plI : DInterval} {pl p : ℝ}
    (hplI : plI.mem pl) (hpl0 : 0 ≤ pl) (hp1 : p ≤ 1) (hp : pl ≤ p) (cnt : Nat) :
    (∑ r ∈ Finset.range cnt, signBinomWeight n p r) ≤ (binomNCumHiAux n plI cnt).toReal := by
  have hsum_pl :
      (∑ r ∈ Finset.range cnt, signBinomWeight n pl r) ≤ (binomNCumHiAux n plI cnt).toReal := by
    induction cnt with
    | zero => simp [binomNCumHiAux, SInt.toReal_zero]
    | succ r ih =>
      rw [Finset.sum_range_succ, binomNCumHiAux, SInt.toReal_add]
      exact add_le_add ih (mem_binomNTermDI hplI r).2
  rcases cnt with _ | k
  · simp [binomNCumHiAux, SInt.toReal_zero]
  · exact (signBinomCDF_antitoneOn n k ⟨hpl0, hp.trans hp1⟩ ⟨hpl0.trans hp, hp1⟩ hp).trans hsum_pl

theorem mem_binomNCdfMidAux {n : Nat} {pmI : DInterval} {pm : ℝ}
    (hpm : pmI.mem pm) (cnt : Nat) :
    (binomNCdfMidAux n pmI cnt).mem (∑ r ∈ Finset.range cnt, signBinomWeight n pm r) := by
  induction cnt with
  | zero => simpa [binomNCdfMidAux] using DInterval.mem_zero
  | succ r ih =>
    rw [Finset.sum_range_succ, binomNCdfMidAux]
    exact DInterval.mem_add ih (mem_binomNTermDI hpm r)

/-! ## 4. Signed Phase Quadratics (`FiniteQuadSpec`, `quadraticCapFiniteDI`) -/

/-- Real evaluation of `q : FiniteQuadSpec` at raw threshold `H : ℝ`. -/
def finiteQuadVal (q : FiniteQuadSpec) (H : ℝ) : ℝ :=
  if 0 ≤ H then q.a.toReal + q.fPlus.toReal * H - q.qBudget.toReal * H ^ 2
  else q.a.toReal + q.fMinus.toReal * (-H) - q.qBudget.toReal * H ^ 2

theorem evalSignedConcaveQuadHiDI_sound {aS fS : SRat} {qU : URat} {l h out : SInt} {x : ℝ}
    (ha : aS.valid = true) (hf : fS.valid = true) (hq : qU.pos = true)
    (hx : x ∈ Icc l.toReal h.toReal)
    (heval : evalSignedConcaveQuadHiDI aS fS qU l h = some out) :
    aS.toReal + fS.toReal * x - qU.toReal * x ^ 2 ≤ out.toReal := by
  unfold evalSignedConcaveQuadHiDI at heval
  dsimp only at heval
  have hq_pos : 0 < qU.toReal := qU.toReal_pos_of_pos hq
  have hq_v : qU.valid = true := URat.valid_of_pos hq
  have haI := DInterval.mem_ofSRat ha
  have hfI := DInterval.mem_ofSRat hf
  have hqI := DInterval.mem_ofURat hq_v
  cases hg2 : (DInterval.mulNat 2 (DInterval.ofURat qU)).posGuard with
  | false => rw [hg2] at heval; simp at heval
  | true =>
    cases hg4 : (DInterval.mulNat 4 (DInterval.ofURat qU)).posGuard with
    | false => rw [hg4] at heval; simp at heval
    | true =>
      rw [hg2, hg4] at heval; simp only [Bool.and_self, ↓reduceIte] at heval
      have hvI := DInterval.mem_divPos hg2 hfI (DInterval.mem_mulNat 2 hqI)
      rw [Nat.cast_ofNat] at hvI
      set vstar := fS.toReal / (2 * qU.toReal)
      have hcsq : ∀ y : ℝ, aS.toReal + fS.toReal * y - qU.toReal * y ^ 2 =
          (aS.toReal + fS.toReal ^ 2 / (4 * qU.toReal)) - qU.toReal * (y - vstar) ^ 2 := by
        intro y; dsimp [vstar]; field_simp [hq_pos.ne']; ring
      split_ifs at heval with hc1 hc2
      · injection heval with h'; subst h'
        have hh_le : h.toReal ≤ vstar := ((SInt.ble_iff_toReal_le _ _).mp hc1).trans hvI.1
        have hmono : aS.toReal + fS.toReal * x - qU.toReal * x ^ 2 ≤
            aS.toReal + fS.toReal * h.toReal - qU.toReal * h.toReal ^ 2 := by
          rw [hcsq x, hcsq h.toReal]
          have hsq : (h.toReal - vstar) ^ 2 ≤ (x - vstar) ^ 2 := by nlinarith [hx.2, hh_le]
          nlinarith [hq_pos, hsq]
        have hm := DInterval.mem_sub
          (DInterval.mem_add haI (DInterval.mem_mul hfI (ptFC_mem h)))
          (DInterval.mem_mul hqI (DInterval.mem_sq (ptFC_mem h)))
        exact hmono.trans hm.2
      · injection heval with h'; subst h'
        have hv_le : vstar ≤ l.toReal := hvI.2.trans ((SInt.ble_iff_toReal_le _ _).mp hc2)
        have hmono : aS.toReal + fS.toReal * x - qU.toReal * x ^ 2 ≤
            aS.toReal + fS.toReal * l.toReal - qU.toReal * l.toReal ^ 2 := by
          rw [hcsq x, hcsq l.toReal]
          have hsq : (l.toReal - vstar) ^ 2 ≤ (x - vstar) ^ 2 := by nlinarith [hx.1, hv_le]
          nlinarith [hq_pos, hsq]
        have hm := DInterval.mem_sub
          (DInterval.mem_add haI (DInterval.mem_mul hfI (ptFC_mem l)))
          (DInterval.mem_mul hqI (DInterval.mem_sq (ptFC_mem l)))
        exact hmono.trans hm.2
      · injection heval with h'; subst h'
        have hm := DInterval.mem_add haI
          (DInterval.mem_divPos hg4 (DInterval.mem_sq hfI) (DInterval.mem_mulNat 4 hqI))
        rw [Nat.cast_ofNat] at hm
        have htop : aS.toReal + fS.toReal * x - qU.toReal * x ^ 2 ≤
            aS.toReal + fS.toReal ^ 2 / (4 * qU.toReal) := by
          rw [hcsq x]
          have : 0 ≤ qU.toReal * (x - vstar) ^ 2 := by positivity
          linarith
        exact htop.trans hm.2

private theorem evalSignedConcaveQuadHiDI_eq_none_iff (aS fS : SRat) (qU : URat) (l h : SInt) :
    evalSignedConcaveQuadHiDI aS fS qU l h = none ↔
      ((DInterval.mulNat 2 (DInterval.ofURat qU)).posGuard &&
       (DInterval.mulNat 4 (DInterval.ofURat qU)).posGuard) = false := by
  unfold evalSignedConcaveQuadHiDI
  dsimp only
  cases ((DInterval.mulNat 2 (DInterval.ofURat qU)).posGuard &&
         (DInterval.mulNat 4 (DInterval.ofURat qU)).posGuard)
  · simp
  · simp only [↓reduceIte]; split_ifs <;> simp

theorem evalFiniteQuadSpecHiDI_sound {q : FiniteQuadSpec} {hI : DInterval} {out : SInt} {H : ℝ}
    (hh : hI.mem H) (heval : evalFiniteQuadSpecHiDI q hI = some out) :
    finiteQuadVal q H ≤ out.toReal := by
  unfold evalFiniteQuadSpecHiDI at heval
  by_cases hv : q.valid = true
  · simp only [hv, ↓reduceIte] at heval
    unfold FiniteQuadSpec.valid at hv
    simp only [Bool.and_eq_true] at hv
    rcases hv with ⟨⟨⟨ha, hfp⟩, hfm⟩, hqb⟩
    unfold finiteQuadVal
    split_ifs with hH0
    · have hb_pos : SInt.ble SInt.zero hI.hi = true :=
        (SInt.ble_iff_toReal_le SInt.zero hI.hi).mpr (by rw [SInt.toReal_zero]; linarith [hh.2])
      simp only [hb_pos, ↓reduceIte] at heval
      have hH_mem : H ∈ Icc (SInt.maxZero hI.lo).toReal hI.hi.toReal := by
        rw [SInt.toReal_maxZero]; exact ⟨max_le hH0 hh.1, hh.2⟩
      cases hp : evalSignedConcaveQuadHiDI q.a q.fPlus q.qBudget (SInt.maxZero hI.lo) hI.hi with
      | none =>
        rw [hp] at heval
        have hqf := (evalSignedConcaveQuadHiDI_eq_none_iff _ _ _ _ _).mp hp
        have hn0 : evalSignedConcaveQuadHiDI q.a q.fMinus q.qBudget
            (SInt.maxZero (SInt.negate hI.hi)) (SInt.negate hI.lo) = none :=
          (evalSignedConcaveQuadHiDI_eq_none_iff _ _ _ _ _).mpr hqf
        rw [hn0, ite_self] at heval; cases heval
      | some p =>
        rw [hp] at heval
        have hp_le := evalSignedConcaveQuadHiDI_sound ha hfp hqb hH_mem hp
        cases hno : (if SInt.ble SInt.zero (SInt.negate hI.lo) then
          evalSignedConcaveQuadHiDI q.a q.fMinus q.qBudget
            (SInt.maxZero (SInt.negate hI.hi)) (SInt.negate hI.lo)
          else none) with
        | none => rw [hno] at heval; injection heval with h'; subst h'; exact hp_le
        | some ng =>
          rw [hno] at heval; injection heval with h'; subst h'
          rw [SInt.toReal_max]; exact hp_le.trans (le_max_left _ _)
    · have hH_neg : H < 0 := lt_of_not_ge hH0
      have hb_neg : SInt.ble SInt.zero (SInt.negate hI.lo) = true :=
        (SInt.ble_iff_toReal_le SInt.zero (SInt.negate hI.lo)).mpr
          (by rw [SInt.toReal_zero, SInt.toReal_negate]; linarith [hh.1])
      simp only [hb_neg, ↓reduceIte] at heval
      have hmH_mem :
          -H ∈ Icc (SInt.maxZero (SInt.negate hI.hi)).toReal (SInt.negate hI.lo).toReal := by
        rw [SInt.toReal_maxZero, SInt.toReal_negate, SInt.toReal_negate]
        exact ⟨max_le (by linarith) (by linarith [hh.2]), by linarith [hh.1]⟩
      cases hn : evalSignedConcaveQuadHiDI q.a q.fMinus q.qBudget
          (SInt.maxZero (SInt.negate hI.hi)) (SInt.negate hI.lo) with
      | none =>
        rw [hn] at heval
        have hqf := (evalSignedConcaveQuadHiDI_eq_none_iff _ _ _ _ _).mp hn
        have hp0 : evalSignedConcaveQuadHiDI q.a q.fPlus q.qBudget
            (SInt.maxZero hI.lo) hI.hi = none :=
          (evalSignedConcaveQuadHiDI_eq_none_iff _ _ _ _ _).mpr hqf
        rw [hp0, ite_self] at heval; cases heval
      | some ng =>
        rw [hn] at heval
        have hn_le := evalSignedConcaveQuadHiDI_sound ha hfm hqb hmH_mem hn
        rw [neg_sq] at hn_le
        cases hpo : (if SInt.ble SInt.zero hI.hi then
          evalSignedConcaveQuadHiDI q.a q.fPlus q.qBudget (SInt.maxZero hI.lo) hI.hi else none) with
        | none => rw [hpo] at heval; injection heval with h'; subst h'; exact hn_le
        | some p =>
          rw [hpo] at heval; injection heval with h'; subst h'
          rw [SInt.toReal_max]; exact hn_le.trans (le_max_right _ _)
  · simp [hv] at heval

theorem maxFiniteQuadSpecsHiDI_sound {hI : DInterval} {H : ℝ} (hh : hI.mem H) :
    ∀ {qs : List FiniteQuadSpec} {out : SInt},
      maxFiniteQuadSpecsHiDI hI qs = some out →
      ∀ q ∈ qs, finiteQuadVal q H ≤ out.toReal
  | [], _, h, _, hmem => by cases hmem
  | [q0], out, h, q, hmem => by
    rcases List.mem_singleton.mp hmem with rfl
    exact evalFiniteQuadSpecHiDI_sound hh h
  | q0 :: q1 :: rest, out, h, q, hmem => by
    unfold maxFiniteQuadSpecsHiDI at h
    cases hv1 : evalFiniteQuadSpecHiDI q0 hI with
    | none => rw [hv1] at h; cases h
    | some v1 =>
      rw [hv1] at h
      cases hv2 : maxFiniteQuadSpecsHiDI hI (q1 :: rest) with
      | none => rw [hv2] at h; cases h
      | some v2 =>
        rw [hv2] at h; injection h with h'; subst h'
        rw [SInt.toReal_max]
        rcases List.mem_cons.mp hmem with rfl | htail
        · exact (evalFiniteQuadSpecHiDI_sound hh hv1).trans (le_max_left _ _)
        · exact (maxFiniteQuadSpecsHiDI_sound hh hv2 q htail).trans (le_max_right _ _)

theorem quadraticCapFiniteDI_sound {n : Nat} (hn : 1 ≤ n) {dCapU : URat} (hdCap_v : dCapU.valid = true)
    {quads : List FiniteQuadSpec} {hI : DInterval} {out : SInt} {D H : ℝ}
    (hh : hI.mem H) (hD_cap : D ≤ dCapU.toReal)
    (hquad : quads ≠ [] → ∃ q ∈ quads, (997 / 15000 : ℝ) * (n : ℝ) * D ≤ finiteQuadVal q H)
    (heval : quadraticCapFiniteDI n dCapU quads hI = some out) :
    D ≤ out.toReal := by
  unfold quadraticCapFiniteDI at heval
  have hdCap_le : D ≤ (DInterval.ofURat dCapU).hi.toReal :=
    hD_cap.trans (DInterval.mem_ofURat hdCap_v).2
  cases quads with
  | nil =>
    injection heval with h'; subst h'
    exact hdCap_le
  | cons q0 qs =>
    dsimp only at heval
    cases hmq : maxFiniteQuadSpecsHiDI hI (q0 :: qs) with
    | none => rw [hmq] at heval; cases heval
    | some bestQ =>
      rw [hmq] at heval; injection heval with h'; subst h'
      rw [SInt.toReal_min]
      refine le_min hdCap_le ?_
      obtain ⟨q, hq_mem, hq_bound⟩ := hquad (List.cons_ne_nil q0 qs)
      have hval_le : finiteQuadVal q H ≤ bestQ.toReal :=
        maxFiniteQuadSpecsHiDI_sound hh hmq q hq_mem
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hn
      have hsc_v : (⟨15000, Nat.mul 997 n⟩ : URat).valid = true := by
        unfold URat.valid; simp only [nat_mul_defFC]
        exact Nat.ble_eq_true_of_le (by omega)
      have hsc_m := DInterval.mem_mul (DInterval.mem_ofURat hsc_v) (ptFC_mem bestQ)
      have hD_le : D ≤ (⟨15000, Nat.mul 997 n⟩ : URat).toReal * bestQ.toReal := by
        unfold URat.toReal; simp only [nat_mul_defFC]; push_cast
        have h997 : (0 : ℝ) < 997 * (n : ℝ) := by positivity
        have h1 : D ≤ (15000 / (997 * (n : ℝ))) * finiteQuadVal q H := by
          rw [div_mul_eq_mul_div, le_div_iff₀ h997]
          linarith [hq_bound]
        exact h1.trans (mul_le_mul_of_nonneg_left hval_le (by positivity))
      exact hD_le.trans hsc_m.2

/-! ## 5. Gated Monotone Sharp-Defect Lower Bounds (`sharpGatesPosDI`, `sharpLowerDI`) -/

private theorem mul_lo_nonneg_of_posGuard_nonneg {aS bS : SInt}
    (ha : (⟨aS, aS⟩ : DInterval).posGuard = true) (hb : 0 ≤ bS.toReal) :
    0 ≤ (DInterval.mul ⟨aS, aS⟩ ⟨bS, bS⟩).lo.toReal := by
  have ha_pos : 0 < aS.toReal := (DInterval.posGuard_iff ⟨aS, aS⟩).mp ha
  have ha_neg : aS.neg = false := by
    rcases aS with ⟨neg, mag⟩
    cases neg
    · rfl
    · exfalso; unfold SInt.toReal SInt.toInt at ha_pos
      simp only [↓reduceIte, Int.cast_neg, Int.cast_natCast, neg_div] at ha_pos
      have : 0 ≤ (mag : ℝ) / (prawitzGridScale : ℝ) := by positivity
      linarith
  rcases bS with ⟨bneg, bmag⟩
  cases bneg
  · have hnn : NonnegDI (DInterval.mul ⟨aS, aS⟩ ⟨⟨false, bmag⟩, ⟨false, bmag⟩⟩) :=
      nonnegDI_mul ⟨ha_neg, ha_neg⟩ ⟨rfl, rfl⟩
    exact hnn.lo_nonneg
  · have hb0 : bmag = 0 := by
      unfold SInt.toReal SInt.toInt at hb
      simp only [↓reduceIte, Int.cast_neg, Int.cast_natCast, neg_div] at hb
      have hle : (bmag : ℝ) / (prawitzGridScale : ℝ) ≤ 0 := by linarith
      have hge : 0 ≤ (bmag : ℝ) / (prawitzGridScale : ℝ) := by positivity
      have heq0 : (bmag : ℝ) = 0 :=
        (div_eq_zero_iff.mp (le_antisymm hle hge)).resolve_right prawitzGridScale_pos.ne'
      exact_mod_cast heq0
    subst hb0
    unfold DInterval.mul SInt.toReal SInt.toInt scaleCeil
    rw [ha_neg]
    simp [nat_div_defFC]

private theorem divPos_sq_lo_nonneg (s a : SInt) :
    0 ≤ (DInterval.divPos (DInterval.sq ⟨s, s⟩) ⟨a, a⟩).lo.toReal := by
  have hsq_nn : NonnegDI (DInterval.sq ⟨s, s⟩) := by
    unfold DInterval.sq; cases s.neg <;> exact ⟨rfl, rfl⟩
  have hdiv_nn : NonnegDI (DInterval.divPos (DInterval.sq ⟨s, s⟩) ⟨a, a⟩) :=
    nonnegDI_mul hsq_nn ⟨rfl, rfl⟩
  exact hdiv_nn.lo_nonneg

private theorem dinterval_sub_one_lo (x : DInterval) :
    (DInterval.sub (DInterval.ofNat 1) x).lo.toReal = 1 - x.hi.toReal := by
  change (SInt.add (DInterval.ofNat 1).lo (SInt.negate x.hi)).toReal = _
  rw [SInt.toReal_add, SInt.toReal_negate, DInterval.toReal_ofNat_lo, Nat.cast_one]
  ring

private theorem inwardPolyLoPt_le_FC (aS bS : SInt) :
    (inwardPolyLoPt aS bS).toReal ≤ inwardConcaveF aS.toReal bS.toReal := by
  unfold inwardPolyLoPt inwardConcaveF
  have ha := ptFC_mem aS
  have hb := ptFC_mem bS
  have hm := DInterval.mem_sub
    (DInterval.mem_sub (DInterval.mem_sub (DInterval.mem_add ha hb) (DInterval.mem_sq ha))
      (DInterval.mem_sq hb))
    (DInterval.mem_mul ha hb)
  linarith [hm.1]

section IrreducibleHelpers

attribute [local irreducible]
  bernstein4BoundsDI inwardPolyLoPt sigma10DI
  DInterval.mul DInterval.divPos DInterval.invPos DInterval.sq DInterval.pow
  DInterval.mulNat DInterval.divNat DInterval.sqrtChecked
  DInterval.ofURat DInterval.ofSRat DInterval.hullURat
  DInterval.add DInterval.sub DInterval.neg DInterval.ofNat DInterval.posGuard
  SInt.add SInt.sub SInt.min SInt.max SInt.maxZero SInt.negate SInt.absVal SInt.ble SInt.blt

private theorem sharpGatesPosDI_sound
    {plI puI vlI s0I s1I : DInterval}
    {o0S o1S dS : SInt}
    {p s0 s1 : ℝ}
    (hgates : sharpGatesPosDI plI puI vlI s0I s1I o0S o1S dS = true)
    (hpI : p ∈ Icc plI.lo.toReal puI.hi.toReal)
    (hpl_pos : 0 ≤ plI.lo.toReal) (hpu_lt1 : puI.hi.toReal ≤ 1)
    (hvl : vlI.lo.toReal ≤ p * (1 - p))
    (hs0_nn : 0 ≤ s0I.lo.toReal) (hs0I : s0I.mem s0)
    (hs1_nn : 0 ≤ s1I.lo.toReal) (hs1I : s1I.mem s1) :
    let σ := sigma10DI.lo.toReal
    2 * dS.toReal < 1 ∧
    ((1 - p) * (σ + 7) * s0 + (1 - p) * (σ + 1) * o0S.toReal ^ 2 ≤
      6 * (p * (1 - p)) * (1 - 2 * dS.toReal)) ∧
    (p * (σ + 5) * s1 + p * (σ - 1) * o1S.toReal ^ 2 ≤
      6 * (p * (1 - p)) * (1 - 2 * dS.toReal)) := by
  unfold sharpGatesPosDI at hgates
  set twoDS := SInt.add dS dS
  by_cases h2d : SInt.blt twoDS (DInterval.ofNat 1).lo = true
  · simp only [h2d, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hgates
    rcases hgates with ⟨hg0_b, hg1_b⟩
    have h2d_lt : 2 * dS.toReal < 1 := by
      have hb := (SInt.blt_iff_toReal_lt twoDS (DInterval.ofNat 1).lo).mp h2d
      dsimp [twoDS] at hb
      rw [SInt.toReal_add, DInterval.toReal_ofNat_lo, Nat.cast_one] at hb
      linarith only [hb]
    set σ := sigma10DI.lo.toReal
    have hσ1 : 1 < σ := sigma10DI_lo_gt_one
    have hσ10 : σ ≤ Real.sqrt 10 := mem_sigma10DI.1
    have hσ_le_hi : σ ≤ sigma10DI.hi.toReal := hσ10.trans mem_sigma10DI.2
    have hp_nn : 0 ≤ p := hpl_pos.trans hpI.1
    have hq_nn : 0 ≤ 1 - p := by linarith only [hpI.2, hpu_lt1]
    have hs0_real_nn : 0 ≤ s0 := hs0_nn.trans hs0I.1
    have hs1_real_nn : 0 ≤ s1 := hs1_nn.trans hs1I.1
    have hg0_pos := (SInt.blt_iff_toReal_lt SInt.zero _).mp hg0_b
    have hg1_pos := (SInt.blt_iff_toReal_lt SInt.zero _).mp hg1_b
    rw [SInt.toReal_zero] at hg0_pos hg1_pos
    have h1sub2d_m : (DInterval.sub (DInterval.ofNat 1) ⟨twoDS, twoDS⟩).mem (1 - 2 * dS.toReal) := by
      have hm := DInterval.mem_sub (DInterval.mem_ofNat 1) (ptFC_mem twoDS)
      dsimp [twoDS] at hm
      rw [Nat.cast_one, SInt.toReal_add] at hm
      convert hm using 1; ring
    have hqHi_m : (DInterval.sub (DInterval.ofNat 1) ⟨plI.lo, plI.lo⟩).mem (1 - plI.lo.toReal) := by
      simpa using DInterval.mem_sub (DInterval.mem_ofNat 1) (ptFC_mem plI.lo)
    have hg0_m := DInterval.mem_sub
      (DInterval.mem_sub
        (DInterval.mem_mul (DInterval.mem_mulNat 6 (ptFC_mem vlI.lo)) h1sub2d_m)
        (DInterval.mem_mul hqHi_m
          (DInterval.mem_mul
            (DInterval.mem_add (ptFC_mem sigma10DI.hi) (DInterval.mem_ofNat 7))
            (ptFC_mem s0I.hi))))
      (DInterval.mem_mul hqHi_m
        (DInterval.mem_mul
          (DInterval.mem_add (ptFC_mem sigma10DI.hi) (DInterval.mem_ofNat 1))
          (DInterval.mem_sq (ptFC_mem o0S))))
    have hg1_m := DInterval.mem_sub
      (DInterval.mem_sub
        (DInterval.mem_mul (DInterval.mem_mulNat 6 (ptFC_mem vlI.lo)) h1sub2d_m)
        (DInterval.mem_mul (ptFC_mem puI.hi)
          (DInterval.mem_mul
            (DInterval.mem_add (ptFC_mem sigma10DI.hi) (DInterval.mem_ofNat 5))
            (ptFC_mem s1I.hi))))
      (DInterval.mem_mul (ptFC_mem puI.hi)
        (DInterval.mem_mul
          (DInterval.mem_sub (ptFC_mem sigma10DI.hi) (DInterval.mem_ofNat 1))
          (DInterval.mem_sq (ptFC_mem o1S))))
    rw [Nat.cast_ofNat, Nat.cast_ofNat, Nat.cast_one] at hg0_m
    rw [Nat.cast_ofNat, Nat.cast_ofNat, Nat.cast_one] at hg1_m
    have hg0_lo := hg0_pos.le.trans hg0_m.1
    have hg1_lo := hg1_pos.le.trans hg1_m.1
    have hv6 : 6 * vlI.lo.toReal * (1 - 2 * dS.toReal) ≤
        6 * (p * (1 - p)) * (1 - 2 * dS.toReal) := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hvl (by norm_num)) (by linarith only [h2d_lt])
    have hgate0_real :
        (1 - p) * (σ + 7) * s0 + (1 - p) * (σ + 1) * o0S.toReal ^ 2 ≤
          6 * (p * (1 - p)) * (1 - 2 * dS.toReal) := by
      have ht1 : (1 - p) * ((σ + 7) * s0) ≤
          (1 - plI.lo.toReal) * ((sigma10DI.hi.toReal + 7) * s0I.hi.toReal) :=
        mul_le_mul (by linarith only [hpI.1])
          (mul_le_mul (by linarith only [hσ_le_hi]) hs0I.2 hs0_real_nn (by linarith only [hσ1, hσ_le_hi]))
          (mul_nonneg (by linarith only [hσ1]) hs0_real_nn) (by linarith only [hpI.1, hq_nn])
      have ht2 : (1 - p) * ((σ + 1) * o0S.toReal ^ 2) ≤
          (1 - plI.lo.toReal) * ((sigma10DI.hi.toReal + 1) * o0S.toReal ^ 2) :=
        mul_le_mul (by linarith only [hpI.1])
          (mul_le_mul_of_nonneg_right (by linarith only [hσ_le_hi]) (sq_nonneg _))
          (mul_nonneg (by linarith only [hσ1]) (sq_nonneg _)) (by linarith only [hpI.1, hq_nn])
      linarith only [hg0_lo, ht1, ht2, hv6]
    have hgate1_real :
        p * (σ + 5) * s1 + p * (σ - 1) * o1S.toReal ^ 2 ≤
          6 * (p * (1 - p)) * (1 - 2 * dS.toReal) := by
      have ht1 : p * ((σ + 5) * s1) ≤
          puI.hi.toReal * ((sigma10DI.hi.toReal + 5) * s1I.hi.toReal) :=
        mul_le_mul hpI.2
          (mul_le_mul (by linarith only [hσ_le_hi]) hs1I.2 hs1_real_nn (by linarith only [hσ1, hσ_le_hi]))
          (mul_nonneg (by linarith only [hσ1]) hs1_real_nn) (hp_nn.trans hpI.2)
      have ht2 : p * ((σ - 1) * o1S.toReal ^ 2) ≤
          puI.hi.toReal * ((sigma10DI.hi.toReal - 1) * o1S.toReal ^ 2) :=
        mul_le_mul hpI.2
          (mul_le_mul_of_nonneg_right (by linarith only [hσ_le_hi]) (sq_nonneg _))
          (mul_nonneg (by linarith only [hσ1]) (sq_nonneg _)) (hp_nn.trans hpI.2)
      linarith only [hg1_lo, ht1, ht2, hv6]
    exact ⟨h2d_lt, hgate0_real, hgate1_real⟩
  · simp [h2d] at hgates

/-- Under `sharpGatesPosDI`, `sharpLowerDI` evaluated at `(a0Floor, a1Floor)` yields a valid
lower bound on `dDef` across all `(a0, a1)` satisfying `a0Floor ≤ a0`, `a1Floor ≤ a1`,
`a0 + a1 ≤ dS`, `s0 ≤ o0S * a0`, and `s1 ≤ o1S * a1`. -/
theorem sharpGatesPosDI_and_sharpLowerDI_sound
    {plI puI vlI vhI sI s0I s1I : DInterval}
    {a0Floor a1Floor o0S o1S dS out : SInt}
    {p s s0 s1 hScale dDef a0 a1 : ℝ}
    (hgates : sharpGatesPosDI plI puI vlI s0I s1I o0S o1S dS = true)
    (hsl : sharpLowerDI plI puI vlI vhI sI s0I s1I a0Floor a1Floor o0S o1S = some out)
    (hpI : p ∈ Icc plI.lo.toReal puI.hi.toReal)
    (hpl_pos : 0 ≤ plI.lo.toReal) (hpu_lt1 : puI.hi.toReal ≤ 1)
    (hvl : vlI.lo.toReal ≤ p * (1 - p)) (hvh : p * (1 - p) ≤ vhI.hi.toReal)
    (hs : s ≤ sI.hi.toReal)
    (hs0_nn : 0 ≤ s0I.lo.toReal) (hs0I : s0I.mem s0)
    (hs1_nn : 0 ≤ s1I.lo.toReal) (hs1I : s1I.mem s1)
    (hs0_supp : s0 ≤ o0S.toReal * a0) (hs1_supp : s1 ≤ o1S.toReal * a1)
    (hh_pos : 0 < hScale) (hh2 : hScale ^ 2 = p * (1 - p) + s)
    (hdDef_nn : 0 ≤ dDef)
    (ha0_fl : a0Floor.toReal ≤ a0) (ha1_fl : a1Floor.toReal ≤ a1)
    (hsum : a0 + a1 ≤ dS.toReal)
    (hsharp : ∀ {σ : ℝ}, 1 ≤ σ → σ ≤ Real.sqrt 10 →
      bernoulliDefectSq σ p + 6 * (p * (1 - p)) * inwardConcaveF a0 a1 +
        (1 - p) * ((3 * p * (σ + 3) - (σ + 7) * a0) * s0 + (σ + 1) * s0 ^ 2 / a0) +
        p * ((3 * (1 - p) * (σ + 1) - (σ + 5) * a1) * s1 + (σ - 1) * s1 ^ 2 / a1) ≤
      dDef * hScale ^ 3) :
    out.toReal ≤ dDef := by
  obtain ⟨h2d_lt, hgate0_real, hgate1_real⟩ :=
    sharpGatesPosDI_sound hgates hpI hpl_pos hpu_lt1 hvl hs0_nn hs0I hs1_nn hs1I
  set σ := sigma10DI.lo.toReal
  have hσ1 : 1 < σ := sigma10DI_lo_gt_one
  have hσ10 : σ ≤ Real.sqrt 10 := mem_sigma10DI.1
  have hsh := hsharp hσ1.le hσ10
  have hp_nn : 0 ≤ p := hpl_pos.trans hpI.1
  have hq_nn : 0 ≤ 1 - p := by linarith only [hpI.2, hpu_lt1]
  have hv_nn : 0 ≤ p * (1 - p) := mul_nonneg hp_nn hq_nn
  have hs0_real_nn : 0 ≤ s0 := hs0_nn.trans hs0I.1
  have hs1_real_nn : 0 ≤ s1 := hs1_nn.trans hs1I.1
  -- 2. Unfold `sharpLowerDI` and set `x_ = max a0Floor (s0 / o0S)`, `y_ = max a1Floor (s1 / o1S)`:
  unfold sharpLowerDI at hsl
  set o0Pt : DInterval := ⟨o0S, o0S⟩
  set o1Pt : DInterval := ⟨o1S, o1S⟩
  by_cases hguard0 : (o0Pt.posGuard && o1Pt.posGuard &&
      SInt.ble SInt.zero a0Floor && SInt.ble SInt.zero a1Floor) = true
  · simp only [hguard0, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hsl
    simp only [Bool.and_eq_true] at hguard0
    rcases hguard0 with ⟨⟨⟨ho0_pg, ho1_pg⟩, ha0Fl_b⟩, ha1Fl_b⟩
    have ho0_pos : 0 < o0S.toReal := (DInterval.posGuard_iff o0Pt).mp ho0_pg
    have ho1_pos : 0 < o1S.toReal := (DInterval.posGuard_iff o1Pt).mp ho1_pg
    have ha0Fl_nn : 0 ≤ a0Floor.toReal := by
      have hb := (SInt.ble_iff_toReal_le SInt.zero a0Floor).mp ha0Fl_b
      rwa [SInt.toReal_zero] at hb
    have ha1Fl_nn : 0 ≤ a1Floor.toReal := by
      have hb := (SInt.ble_iff_toReal_le SInt.zero a1Floor).mp ha1Fl_b
      rwa [SInt.toReal_zero] at hb
    set x_ := max a0Floor.toReal (s0 / o0S.toReal)
    set y_ := max a1Floor.toReal (s1 / o1S.toReal)
    have hx_nn : 0 ≤ x_ := le_max_of_le_left ha0Fl_nn
    have hy_nn : 0 ≤ y_ := le_max_of_le_left ha1Fl_nn
    have hx_le_a0 : x_ ≤ a0 :=
      max_le ha0_fl ((div_le_iff₀ ho0_pos).mpr (hs0_supp.trans_eq (mul_comm _ _)))
    have hy_le_a1 : y_ ≤ a1 :=
      max_le ha1_fl ((div_le_iff₀ ho1_pos).mpr (hs1_supp.trans_eq (mul_comm _ _)))
    have ha0_nn : 0 ≤ a0 := hx_nn.trans hx_le_a0
    have ha1_nn : 0 ≤ a1 := hy_nn.trans hy_le_a1
    -- Monotonicity step 1: replace `a0` by `x_`!
    have hmono_x :
        6 * (p * (1 - p)) * inwardConcaveF x_ a1 +
          (1 - p) * ((3 * p * (σ + 3) - (σ + 7) * x_) * s0 + (σ + 1) * s0 ^ 2 / x_) ≤
        6 * (p * (1 - p)) * inwardConcaveF a0 a1 +
          (1 - p) * ((3 * p * (σ + 3) - (σ + 7) * a0) * s0 + (σ + 1) * s0 ^ 2 / a0) := by
      have hinw_diff : inwardConcaveF a0 a1 - inwardConcaveF x_ a1 =
          (a0 - x_) * (1 - a0 - x_ - a1) := by unfold inwardConcaveF; ring
      have hsum2d : 1 - 2 * dS.toReal ≤ 1 - a0 - x_ - a1 := by linarith only [hsum, hx_le_a0, ha1_nn]
      have hinw_step : 6 * (p * (1 - p)) * (a0 - x_) * (1 - 2 * dS.toReal) ≤
          6 * (p * (1 - p)) * (inwardConcaveF a0 a1 - inwardConcaveF x_ a1) := by
        refine (mul_le_mul_of_nonneg_left hsum2d
          (mul_nonneg (mul_nonneg (by norm_num) hv_nn) (sub_nonneg.mpr hx_le_a0))).trans_eq ?_
        rw [hinw_diff]; ring
      rcases eq_or_lt_of_le hx_nn with hx0 | hx_pos
      · have hs0_z : s0 = 0 := by
          have hdiv0 : s0 / o0S.toReal ≤ 0 := (le_max_right _ _).trans_eq hx0.symm
          have hs0_le0 : s0 ≤ 0 := by simpa [div_le_iff₀ ho0_pos] using hdiv0
          exact le_antisymm hs0_le0 hs0_real_nn
        rw [hs0_z]; simp only [mul_zero, zero_pow (by decide : 2 ≠ 0), zero_div, add_zero]
        have : 0 ≤ 6 * (p * (1 - p)) * (a0 - x_) * (1 - 2 * dS.toReal) :=
          mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hv_nn) (sub_nonneg.mpr hx_le_a0))
            (by linarith only [h2d_lt])
        linarith only [hinw_step, this]
      · have ha0_pos : 0 < a0 := hx_pos.trans_le hx_le_a0
        have hs0_x : s0 ≤ o0S.toReal * x_ :=
          ((div_le_iff₀ ho0_pos).mp (le_max_right _ _)).trans_eq (mul_comm _ _)
        have hquot_le : s0 ^ 2 / (a0 * x_) ≤ o0S.toReal ^ 2 := by
          rw [div_le_iff₀ (mul_pos ha0_pos hx_pos)]
          have hm := mul_le_mul hs0_supp hs0_x hs0_real_nn (mul_nonneg ho0_pos.le ha0_nn)
          linarith only [hm,
            show (o0S.toReal * a0) * (o0S.toReal * x_) = o0S.toReal ^ 2 * (a0 * x_) by ring,
            show s0 * s0 = s0 ^ 2 by ring]
        have hrec_diff :
            (1 - p) * ((3 * p * (σ + 3) - (σ + 7) * a0) * s0 + (σ + 1) * s0 ^ 2 / a0) -
              (1 - p) * ((3 * p * (σ + 3) - (σ + 7) * x_) * s0 + (σ + 1) * s0 ^ 2 / x_) =
            -(a0 - x_) * ((1 - p) * (σ + 7) * s0 + (1 - p) * (σ + 1) * (s0 ^ 2 / (a0 * x_))) := by
          field_simp [ha0_pos.ne', hx_pos.ne']; ring
        have hbr_le :
            (1 - p) * (σ + 7) * s0 + (1 - p) * (σ + 1) * (s0 ^ 2 / (a0 * x_)) ≤
              6 * (p * (1 - p)) * (1 - 2 * dS.toReal) := by
          have hq2 : (1 - p) * (σ + 1) * (s0 ^ 2 / (a0 * x_)) ≤
              (1 - p) * (σ + 1) * o0S.toReal ^ 2 :=
            mul_le_mul_of_nonneg_left hquot_le (mul_nonneg hq_nn (by linarith only [hσ1]))
          linarith only [hq2, hgate0_real]
        have hmul_br := mul_le_mul_of_nonneg_left hbr_le (sub_nonneg.mpr hx_le_a0)
        linarith only [hinw_step, hrec_diff, hmul_br]
    -- Monotonicity step 2: replace `a1` by `y_`!
    have hmono_y :
        6 * (p * (1 - p)) * inwardConcaveF x_ y_ +
          p * ((3 * (1 - p) * (σ + 1) - (σ + 5) * y_) * s1 + (σ - 1) * s1 ^ 2 / y_) ≤
        6 * (p * (1 - p)) * inwardConcaveF x_ a1 +
          p * ((3 * (1 - p) * (σ + 1) - (σ + 5) * a1) * s1 + (σ - 1) * s1 ^ 2 / a1) := by
      have hinw_diff : inwardConcaveF x_ a1 - inwardConcaveF x_ y_ =
          (a1 - y_) * (1 - x_ - a1 - y_) := by unfold inwardConcaveF; ring
      have hsum2d : 1 - 2 * dS.toReal ≤ 1 - x_ - a1 - y_ := by
        linarith only [hsum, hx_le_a0, hy_le_a1, hx_nn]
      have hinw_step : 6 * (p * (1 - p)) * (a1 - y_) * (1 - 2 * dS.toReal) ≤
          6 * (p * (1 - p)) * (inwardConcaveF x_ a1 - inwardConcaveF x_ y_) := by
        refine (mul_le_mul_of_nonneg_left hsum2d
          (mul_nonneg (mul_nonneg (by norm_num) hv_nn) (sub_nonneg.mpr hy_le_a1))).trans_eq ?_
        rw [hinw_diff]; ring
      rcases eq_or_lt_of_le hy_nn with hy0 | hy_pos
      · have hs1_z : s1 = 0 := by
          have hdiv0 : s1 / o1S.toReal ≤ 0 := (le_max_right _ _).trans_eq hy0.symm
          have hs1_le0 : s1 ≤ 0 := by simpa [div_le_iff₀ ho1_pos] using hdiv0
          exact le_antisymm hs1_le0 hs1_real_nn
        rw [hs1_z]; simp only [mul_zero, zero_pow (by decide : 2 ≠ 0), zero_div, add_zero]
        have : 0 ≤ 6 * (p * (1 - p)) * (a1 - y_) * (1 - 2 * dS.toReal) :=
          mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hv_nn) (sub_nonneg.mpr hy_le_a1))
            (by linarith only [h2d_lt])
        linarith only [hinw_step, this]
      · have ha1_pos : 0 < a1 := hy_pos.trans_le hy_le_a1
        have hs1_y : s1 ≤ o1S.toReal * y_ :=
          ((div_le_iff₀ ho1_pos).mp (le_max_right _ _)).trans_eq (mul_comm _ _)
        have hquot_le : s1 ^ 2 / (a1 * y_) ≤ o1S.toReal ^ 2 := by
          rw [div_le_iff₀ (mul_pos ha1_pos hy_pos)]
          have hm := mul_le_mul hs1_supp hs1_y hs1_real_nn (mul_nonneg ho1_pos.le ha1_nn)
          linarith only [hm,
            show (o1S.toReal * a1) * (o1S.toReal * y_) = o1S.toReal ^ 2 * (a1 * y_) by ring,
            show s1 * s1 = s1 ^ 2 by ring]
        have hrec_diff :
            p * ((3 * (1 - p) * (σ + 1) - (σ + 5) * a1) * s1 + (σ - 1) * s1 ^ 2 / a1) -
              p * ((3 * (1 - p) * (σ + 1) - (σ + 5) * y_) * s1 + (σ - 1) * s1 ^ 2 / y_) =
            -(a1 - y_) * (p * (σ + 5) * s1 + p * (σ - 1) * (s1 ^ 2 / (a1 * y_))) := by
          field_simp [ha1_pos.ne', hy_pos.ne']; ring
        have hbr_le :
            p * (σ + 5) * s1 + p * (σ - 1) * (s1 ^ 2 / (a1 * y_)) ≤
              6 * (p * (1 - p)) * (1 - 2 * dS.toReal) := by
          have hp2 : p * (σ - 1) * (s1 ^ 2 / (a1 * y_)) ≤
              p * (σ - 1) * o1S.toReal ^ 2 :=
            mul_le_mul_of_nonneg_left hquot_le (mul_nonneg hp_nn (by linarith only [hσ1]))
          linarith only [hp2, hgate1_real]
        have hmul_br := mul_le_mul_of_nonneg_left hbr_le (sub_nonneg.mpr hy_le_a1)
        linarith only [hinw_step, hrec_diff, hmul_br]
    have hsh_xy :
        bernoulliDefectSq σ p + 6 * (p * (1 - p)) * inwardConcaveF x_ y_ +
          (1 - p) * ((3 * p * (σ + 3) - (σ + 7) * x_) * s0 + (σ + 1) * s0 ^ 2 / x_) +
          p * ((3 * (1 - p) * (σ + 1) - (σ + 5) * y_) * s1 + (σ - 1) * s1 ^ 2 / y_) ≤
        dDef * hScale ^ 3 := by
      linarith only [hsh, hmono_x, hmono_y]
    clear hsh hmono_x hmono_y hgate0_real hgate1_real
    -- 3. Interval lower bound on the evaluated `(x_, y_)` expression in `sharpLowerDI`:
    set a0Lo := SInt.max a0Floor (DInterval.divPos ⟨s0I.lo, s0I.lo⟩ o0Pt).lo
    set a0Hi := SInt.max a0Floor (DInterval.divPos ⟨s0I.hi, s0I.hi⟩ o0Pt).hi
    set a1Lo := SInt.max a1Floor (DInterval.divPos ⟨s1I.lo, s1I.lo⟩ o1Pt).lo
    set a1Hi := SInt.max a1Floor (DInterval.divPos ⟨s1I.hi, s1I.hi⟩ o1Pt).hi
    have hx_in : x_ ∈ Icc a0Lo.toReal a0Hi.toReal := by
      constructor
      · dsimp [a0Lo, x_]; rw [SInt.toReal_max]
        refine max_le_max le_rfl ?_
        exact (DInterval.mem_divPos ho0_pg (ptFC_mem s0I.lo) (ptFC_mem o0S)).1.trans
          (div_le_div_of_nonneg_right hs0I.1 ho0_pos.le)
      · dsimp [a0Hi, x_]; rw [SInt.toReal_max]
        refine max_le_max le_rfl ?_
        exact (div_le_div_of_nonneg_right hs0I.2 ho0_pos.le).trans
          (DInterval.mem_divPos ho0_pg (ptFC_mem s0I.hi) (ptFC_mem o0S)).2
    have hy_in : y_ ∈ Icc a1Lo.toReal a1Hi.toReal := by
      constructor
      · dsimp [a1Lo, y_]; rw [SInt.toReal_max]
        refine max_le_max le_rfl ?_
        exact (DInterval.mem_divPos ho1_pg (ptFC_mem s1I.lo) (ptFC_mem o1S)).1.trans
          (div_le_div_of_nonneg_right hs1I.1 ho1_pos.le)
      · dsimp [a1Hi, y_]; rw [SInt.toReal_max]
        refine max_le_max le_rfl ?_
        exact (div_le_div_of_nonneg_right hs1I.2 ho1_pos.le).trans
          (DInterval.mem_divPos ho1_pg (ptFC_mem s1I.hi) (ptFC_mem o1S)).2
    have ha0Lo_nn : 0 ≤ a0Lo.toReal := by
      dsimp [a0Lo]; rw [SInt.toReal_max]; exact le_max_of_le_left ha0Fl_nn
    have ha1Lo_nn : 0 ≤ a1Lo.toReal := by
      dsimp [a1Lo]; rw [SInt.toReal_max]; exact le_max_of_le_left ha1Fl_nn
    set s0l : DInterval := ⟨s0I.lo, s0I.lo⟩
    set s1l : DInterval := ⟨s1I.lo, s1I.lo⟩
    set a0FlPt : DInterval := ⟨a0Floor, a0Floor⟩
    set a1FlPt : DInterval := ⟨a1Floor, a1Floor⟩
    set r0S := if a0FlPt.posGuard then
        SInt.min (DInterval.divPos (DInterval.sq s0l) a0FlPt).lo (DInterval.mul o0Pt s0l).lo
      else (DInterval.mul o0Pt s0l).lo
    set r1S := if a1FlPt.posGuard then
        SInt.min (DInterval.divPos (DInterval.sq s1l) a1FlPt).lo (DInterval.mul o1Pt s1l).lo
      else (DInterval.mul o1Pt s1l).lo
    have hr0_bnds : 0 ≤ r0S.toReal ∧ r0S.toReal ≤ s0 ^ 2 / x_ := by
      have hmul0_nn := mul_lo_nonneg_of_posGuard_nonneg ho0_pg hs0_nn
      have hnn : 0 ≤ r0S.toReal := by
        dsimp [r0S]; split_ifs with hp0
        · rw [SInt.toReal_min]
          exact le_min (divPos_sq_lo_nonneg s0I.lo a0Floor) hmul0_nn
        · exact hmul0_nn
      refine ⟨hnn, ?_⟩
      rcases le_or_gt a0Floor.toReal (s0 / o0S.toReal) with hfl_le | hfl_gt
      · have hx_eq : x_ = s0 / o0S.toReal := max_eq_right hfl_le
        have hmul_le : (DInterval.mul o0Pt s0l).lo.toReal ≤ s0 ^ 2 / x_ := by
          have hm := (DInterval.mem_mul (ptFC_mem o0S) (ptFC_mem s0I.lo)).1
          rcases eq_or_lt_of_le hs0_real_nn with hs00 | hs0_pos
          · have hl0 : s0I.lo.toReal = 0 := le_antisymm (hs0I.1.trans_eq hs00.symm) hs0_nn
            rw [hl0, mul_zero] at hm
            rw [← hs00]
            simpa using hm
          · rw [hx_eq]
            have hid : s0 ^ 2 / (s0 / o0S.toReal) = o0S.toReal * s0 := by
              field_simp [hs0_pos.ne', ho0_pos.ne']
            rw [hid]
            exact hm.trans (mul_le_mul_of_nonneg_left hs0I.1 ho0_pos.le)
        dsimp [r0S]; split_ifs
        · rw [SInt.toReal_min]; exact (min_le_right _ _).trans hmul_le
        · exact hmul_le
      · have hx_eq : x_ = a0Floor.toReal := max_eq_left hfl_gt.le
        have ha0Fl_pos : 0 < a0Floor.toReal :=
          (div_nonneg hs0_real_nn ho0_pos.le).trans_lt hfl_gt
        have hp0 : a0FlPt.posGuard = true := (DInterval.posGuard_iff a0FlPt).mpr ha0Fl_pos
        dsimp [r0S]; simp only [hp0, ↓reduceIte, SInt.toReal_min]
        have hm := DInterval.mem_divPos hp0 (DInterval.mem_sq (ptFC_mem s0I.lo)) (ptFC_mem a0Floor)
        rw [hx_eq]
        exact (min_le_left _ _).trans (hm.1.trans
          (div_le_div_of_nonneg_right (pow_le_pow_left₀ hs0_nn hs0I.1 2) ha0Fl_pos.le))
    have hr1_bnds : 0 ≤ r1S.toReal ∧ r1S.toReal ≤ s1 ^ 2 / y_ := by
      have hmul1_nn := mul_lo_nonneg_of_posGuard_nonneg ho1_pg hs1_nn
      have hnn : 0 ≤ r1S.toReal := by
        dsimp [r1S]; split_ifs with hp1
        · rw [SInt.toReal_min]
          exact le_min (divPos_sq_lo_nonneg s1I.lo a1Floor) hmul1_nn
        · exact hmul1_nn
      refine ⟨hnn, ?_⟩
      rcases le_or_gt a1Floor.toReal (s1 / o1S.toReal) with hfl_le | hfl_gt
      · have hy_eq : y_ = s1 / o1S.toReal := max_eq_right hfl_le
        have hmul_le : (DInterval.mul o1Pt s1l).lo.toReal ≤ s1 ^ 2 / y_ := by
          have hm := (DInterval.mem_mul (ptFC_mem o1S) (ptFC_mem s1I.lo)).1
          rcases eq_or_lt_of_le hs1_real_nn with hs10 | hs1_pos
          · have hl0 : s1I.lo.toReal = 0 := le_antisymm (hs1I.1.trans_eq hs10.symm) hs1_nn
            rw [hl0, mul_zero] at hm
            rw [← hs10]
            simpa using hm
          · rw [hy_eq]
            have hid : s1 ^ 2 / (s1 / o1S.toReal) = o1S.toReal * s1 := by
              field_simp [hs1_pos.ne', ho1_pos.ne']
            rw [hid]
            exact hm.trans (mul_le_mul_of_nonneg_left hs1I.1 ho1_pos.le)
        dsimp [r1S]; split_ifs
        · rw [SInt.toReal_min]; exact (min_le_right _ _).trans hmul_le
        · exact hmul_le
      · have hy_eq : y_ = a1Floor.toReal := max_eq_left hfl_gt.le
        have ha1Fl_pos : 0 < a1Floor.toReal :=
          (div_nonneg hs1_real_nn ho1_pos.le).trans_lt hfl_gt
        have hp1 : a1FlPt.posGuard = true := (DInterval.posGuard_iff a1FlPt).mpr ha1Fl_pos
        dsimp [r1S]; simp only [hp1, ↓reduceIte, SInt.toReal_min]
        have hm := DInterval.mem_divPos hp1 (DInterval.mem_sq (ptFC_mem s1I.lo)) (ptFC_mem a1Floor)
        rw [hy_eq]
        exact (min_le_left _ _).trans (hm.1.trans
          (div_le_div_of_nonneg_right (pow_le_pow_left₀ hs1_nn hs1I.1 2) ha1Fl_pos.le))
    set inw := inwardPolyLoPt a0Lo a1Lo
    set one := DInterval.ofNat 1
    set ss : DInterval := ⟨sigma10DI.lo, sigma10DI.lo⟩
    set qLo := DInterval.sub one ⟨puI.hi, puI.hi⟩
    set plLo : DInterval := ⟨plI.lo, plI.lo⟩
    set c0 := DInterval.sub
      (DInterval.mul (DInterval.mulNat 3 plLo) (DInterval.add ss (DInterval.ofNat 3)))
      (DInterval.mul (DInterval.add ss (DInterval.ofNat 7)) ⟨a0Hi, a0Hi⟩)
    set c1 := DInterval.sub
      (DInterval.mul (DInterval.mulNat 3 qLo) (DInterval.add ss one))
      (DInterval.mul (DInterval.add ss (DInterval.ofNat 5)) ⟨a1Hi, a1Hi⟩)
    by_cases hcond : (SInt.ble SInt.zero inw && SInt.blt SInt.zero c0.lo &&
        SInt.blt SInt.zero c1.lo && SInt.blt (SInt.add a0Lo a1Lo) one.lo) = true
    · simp only [hcond, ↓reduceIte] at hsl
      simp only [Bool.and_eq_true] at hcond
      rcases hcond with ⟨⟨⟨hinw_b, hc0_b⟩, hc1_b⟩, _⟩
      set h2Hi := DInterval.add ⟨vhI.hi, vhI.hi⟩ ⟨sI.hi, sI.hi⟩
      cases hh3 : DInterval.sqrtChecked (DInterval.pow h2Hi 3) with
      | none => rw [hh3] at hsl; cases hsl
      | some h3Hi =>
        rw [hh3] at hsl; dsimp only at hsl
        set h3Pt : DInterval := ⟨h3Hi.hi, h3Hi.hi⟩
        cases hh3p : h3Pt.posGuard with
        | false => rw [hh3p] at hsl; cases hsl
        | true =>
          rw [hh3p] at hsl; simp only [↓reduceIte, Option.some.injEq] at hsl
          set coBin : Coeffs5DI :=
            ⟨DInterval.zero, DInterval.sub ss one,
             DInterval.sub (DInterval.neg (DInterval.mulNat 3 ss)) (DInterval.ofNat 3),
             DInterval.add (DInterval.mulNat 4 ss) (DInterval.ofNat 10),
             DInterval.sub (DInterval.neg (DInterval.mulNat 2 ss)) (DInterval.ofNat 6)⟩
          set binLo := (bernstein4BoundsDI coBin plLo ⟨puI.hi, puI.hi⟩).1
          set raw := DInterval.add
            (DInterval.add
              (DInterval.add ⟨binLo, binLo⟩
                (DInterval.mul (DInterval.mulNat 6 ⟨vlI.lo, vlI.lo⟩) ⟨inw, inw⟩))
              (DInterval.mul plLo
                (DInterval.add (DInterval.mul s1l c1)
                  (DInterval.mul (DInterval.sub ss one) ⟨r1S, r1S⟩))))
            (DInterval.mul qLo
              (DInterval.add (DInterval.mul s0l c0)
                (DInterval.mul (DInterval.add ss one) ⟨r0S, r0S⟩)))
          have hout_eq :
              (DInterval.divPos ⟨SInt.maxZero raw.lo, SInt.maxZero raw.lo⟩ h3Pt).lo = out := hsl
          clear hsl
          have hinw_nn : 0 ≤ inw.toReal := by
            have hb := (SInt.ble_iff_toReal_le SInt.zero inw).mp hinw_b
            rwa [SInt.toReal_zero] at hb
          have hinw_le_xy : inw.toReal ≤ inwardConcaveF x_ y_ := by
            have hid : inwardConcaveF x_ y_ - inwardConcaveF a0Lo.toReal a1Lo.toReal =
                (x_ - a0Lo.toReal) * (1 - (x_ + y_) - a0Lo.toReal) +
                  (y_ - a1Lo.toReal) * (1 - (a0Lo.toReal + y_) - a1Lo.toReal) := by
              unfold inwardConcaveF; ring
            have hxy_d : x_ + y_ ≤ dS.toReal := by linarith only [hx_le_a0, hy_le_a1, hsum]
            have hp1 : 0 ≤ (x_ - a0Lo.toReal) * (1 - (x_ + y_) - a0Lo.toReal) :=
              mul_nonneg (sub_nonneg.mpr hx_in.1)
                (by linarith only [hxy_d, hx_in.1, hy_nn, h2d_lt])
            have hp2 : 0 ≤ (y_ - a1Lo.toReal) * (1 - (a0Lo.toReal + y_) - a1Lo.toReal) :=
              mul_nonneg (sub_nonneg.mpr hy_in.1)
                (by linarith only [hxy_d, hx_in.1, hy_in.1, ha0Lo_nn, h2d_lt])
            linarith only [inwardPolyLoPt_le_FC a0Lo a1Lo, hid, hp1, hp2]
          have hss_m : ss.mem σ := ⟨le_rfl, le_rfl⟩
          have hqLo_m : qLo.mem (1 - puI.hi.toReal) := by
            simpa [qLo, one] using DInterval.mem_sub (DInterval.mem_ofNat 1) (ptFC_mem puI.hi)
          have hc0_m : c0.mem (3 * plI.lo.toReal * (σ + 3) - (σ + 7) * a0Hi.toReal) := by
            have hm := DInterval.mem_sub
              (DInterval.mem_mul (DInterval.mem_mulNat 3 (ptFC_mem plI.lo))
                (DInterval.mem_add hss_m (DInterval.mem_ofNat 3)))
              (DInterval.mem_mul (DInterval.mem_add hss_m (DInterval.mem_ofNat 7)) (ptFC_mem a0Hi))
            push_cast at hm; exact hm
          have hc1_m : c1.mem (3 * (1 - puI.hi.toReal) * (σ + 1) - (σ + 5) * a1Hi.toReal) := by
            have hm := DInterval.mem_sub
              (DInterval.mem_mul (DInterval.mem_mulNat 3 hqLo_m)
                (DInterval.mem_add hss_m (DInterval.mem_ofNat 1)))
              (DInterval.mem_mul (DInterval.mem_add hss_m (DInterval.mem_ofNat 5)) (ptFC_mem a1Hi))
            push_cast at hm; exact hm
          have hbin_le : binLo.toReal ≤ bernoulliDefectSq σ p := by
            have hco1 : coBin.c1.mem (σ - 1) := by
              simpa using DInterval.mem_sub hss_m (DInterval.mem_ofNat 1)
            have hco2 : coBin.c2.mem (-3 * σ - 3) := by
              have hm := DInterval.mem_sub (DInterval.mem_neg (DInterval.mem_mulNat 3 hss_m))
                (DInterval.mem_ofNat 3)
              convert hm using 1; push_cast; ring
            have hco3 : coBin.c3.mem (4 * σ + 10) := by
              have hm := DInterval.mem_add (DInterval.mem_mulNat 4 hss_m) (DInterval.mem_ofNat 10)
              push_cast at hm; exact hm
            have hco4 : coBin.c4.mem (-2 * σ - 6) := by
              have hm := DInterval.mem_sub (DInterval.mem_neg (DInterval.mem_mulNat 2 hss_m))
                (DInterval.mem_ofNat 6)
              convert hm using 1; push_cast; ring
            obtain ⟨_, _, _, hbin_min⟩ := bernstein4BoundsDI_sound DInterval.mem_zero
              hco1 hco2 hco3 hco4 (ptFC_mem plI.lo) (ptFC_mem puI.hi)
            refine (hbin_min p hpI).trans_eq ?_
            unfold bernoulliDefectSq; ring
          clear_value binLo coBin
          have hraw_m : raw.mem
              ((binLo.toReal + 6 * vlI.lo.toReal * inw.toReal +
                plI.lo.toReal * (s1I.lo.toReal *
                  (3 * (1 - puI.hi.toReal) * (σ + 1) - (σ + 5) * a1Hi.toReal) +
                  (σ - 1) * r1S.toReal)) +
                (1 - puI.hi.toReal) * (s0I.lo.toReal *
                  (3 * plI.lo.toReal * (σ + 3) - (σ + 7) * a0Hi.toReal) +
                  (σ + 1) * r0S.toReal)) := by
            have hm := DInterval.mem_add
              (DInterval.mem_add
                (DInterval.mem_add (ptFC_mem binLo)
                  (DInterval.mem_mul (DInterval.mem_mulNat 6 (ptFC_mem vlI.lo)) (ptFC_mem inw)))
                (DInterval.mem_mul (ptFC_mem plI.lo)
                  (DInterval.mem_add (DInterval.mem_mul (ptFC_mem s1I.lo) hc1_m)
                    (DInterval.mem_mul (DInterval.mem_sub hss_m (DInterval.mem_ofNat 1))
                      (ptFC_mem r1S)))))
              (DInterval.mem_mul hqLo_m
                (DInterval.mem_add (DInterval.mem_mul (ptFC_mem s0I.lo) hc0_m)
                  (DInterval.mem_mul (DInterval.mem_add hss_m (DInterval.mem_ofNat 1))
                    (ptFC_mem r0S))))
            push_cast at hm
            simpa only [mul_assoc] using hm
          have hc0_pos : 0 < c0.lo.toReal := by
            have hb := (SInt.blt_iff_toReal_lt SInt.zero c0.lo).mp hc0_b
            rwa [SInt.toReal_zero] at hb
          have hc1_pos : 0 < c1.lo.toReal := by
            have hb := (SInt.blt_iff_toReal_lt SInt.zero c1.lo).mp hc1_b
            rwa [SInt.toReal_zero] at hb
          have hinw_term : 6 * vlI.lo.toReal * inw.toReal ≤
              6 * (p * (1 - p)) * inwardConcaveF x_ y_ := by
            rcases le_or_gt 0 vlI.lo.toReal with hv0 | hvneg
            · have hmul := mul_le_mul hvl hinw_le_xy hinw_nn hv_nn
              linarith only [hmul]
            · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith only [hvneg]) hinw_nn).trans
                (mul_nonneg (mul_nonneg (by norm_num) hv_nn) (hinw_nn.trans hinw_le_xy))
          have ht0_le :
              (1 - puI.hi.toReal) * (s0I.lo.toReal *
                (3 * plI.lo.toReal * (σ + 3) - (σ + 7) * a0Hi.toReal) +
                (σ + 1) * r0S.toReal) ≤
              (1 - p) * ((3 * p * (σ + 3) - (σ + 7) * x_) * s0 + (σ + 1) * s0 ^ 2 / x_) := by
            have hc_lo_nn : 0 ≤ 3 * plI.lo.toReal * (σ + 3) - (σ + 7) * a0Hi.toReal :=
              hc0_pos.le.trans hc0_m.1
            have hcoef : 3 * plI.lo.toReal * (σ + 3) - (σ + 7) * a0Hi.toReal ≤
                3 * p * (σ + 3) - (σ + 7) * x_ := by
              have h1 := mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hpI.1 (by norm_num : (0 : ℝ) ≤ 3))
                (by linarith only [hσ1] : 0 ≤ σ + 3)
              have h2 := mul_le_mul_of_nonneg_left hx_in.2 (by linarith only [hσ1] : 0 ≤ σ + 7)
              linarith only [h1, h2]
            have hi1 : s0I.lo.toReal * (3 * plI.lo.toReal * (σ + 3) - (σ + 7) * a0Hi.toReal) ≤
                (3 * p * (σ + 3) - (σ + 7) * x_) * s0 := by
              have := mul_le_mul hcoef hs0I.1 hs0_nn (hc_lo_nn.trans hcoef)
              linarith only [this,
                show s0I.lo.toReal * (3 * plI.lo.toReal * (σ + 3) - (σ + 7) * a0Hi.toReal) =
                  (3 * plI.lo.toReal * (σ + 3) - (σ + 7) * a0Hi.toReal) * s0I.lo.toReal by ring]
            have hi2 : (σ + 1) * r0S.toReal ≤ (σ + 1) * s0 ^ 2 / x_ := by
              have := mul_le_mul_of_nonneg_left hr0_bnds.2 (by linarith only [hσ1] : 0 ≤ σ + 1)
              linarith only [this, show (σ + 1) * (s0 ^ 2 / x_) = (σ + 1) * s0 ^ 2 / x_ by ring]
            exact mul_le_mul (by linarith only [hpI.2]) (add_le_add hi1 hi2)
              (add_nonneg (mul_nonneg hs0_nn hc_lo_nn)
                (mul_nonneg (by linarith only [hσ1]) hr0_bnds.1)) hq_nn
          have ht1_le :
              plI.lo.toReal * (s1I.lo.toReal *
                (3 * (1 - puI.hi.toReal) * (σ + 1) - (σ + 5) * a1Hi.toReal) +
                (σ - 1) * r1S.toReal) ≤
              p * ((3 * (1 - p) * (σ + 1) - (σ + 5) * y_) * s1 + (σ - 1) * s1 ^ 2 / y_) := by
            have hc_lo_nn : 0 ≤ 3 * (1 - puI.hi.toReal) * (σ + 1) - (σ + 5) * a1Hi.toReal :=
              hc1_pos.le.trans hc1_m.1
            have hcoef : 3 * (1 - puI.hi.toReal) * (σ + 1) - (σ + 5) * a1Hi.toReal ≤
                3 * (1 - p) * (σ + 1) - (σ + 5) * y_ := by
              have h1 := mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (by linarith only [hpI.2] : 1 - puI.hi.toReal ≤ 1 - p)
                  (by norm_num : (0 : ℝ) ≤ 3))
                (by linarith only [hσ1] : 0 ≤ σ + 1)
              have h2 := mul_le_mul_of_nonneg_left hy_in.2 (by linarith only [hσ1] : 0 ≤ σ + 5)
              linarith only [h1, h2]
            have hi1 : s1I.lo.toReal * (3 * (1 - puI.hi.toReal) * (σ + 1) - (σ + 5) * a1Hi.toReal) ≤
                (3 * (1 - p) * (σ + 1) - (σ + 5) * y_) * s1 := by
              have := mul_le_mul hcoef hs1I.1 hs1_nn (hc_lo_nn.trans hcoef)
              linarith only [this,
                show s1I.lo.toReal * (3 * (1 - puI.hi.toReal) * (σ + 1) - (σ + 5) * a1Hi.toReal) =
                  (3 * (1 - puI.hi.toReal) * (σ + 1) - (σ + 5) * a1Hi.toReal) * s1I.lo.toReal by ring]
            have hi2 : (σ - 1) * r1S.toReal ≤ (σ - 1) * s1 ^ 2 / y_ := by
              have := mul_le_mul_of_nonneg_left hr1_bnds.2 (by linarith only [hσ1] : 0 ≤ σ - 1)
              linarith only [this, show (σ - 1) * (s1 ^ 2 / y_) = (σ - 1) * s1 ^ 2 / y_ by ring]
            exact mul_le_mul hpI.1 (add_le_add hi1 hi2)
              (add_nonneg (mul_nonneg hs1_nn hc_lo_nn)
                (mul_nonneg (by linarith only [hσ1]) hr1_bnds.1)) hp_nn
          have hrawPos_le : (SInt.maxZero raw.lo).toReal ≤ dDef * hScale ^ 3 := by
            rw [SInt.toReal_maxZero]
            exact max_le (mul_nonneg hdDef_nn (pow_nonneg hh_pos.le 3))
              (hraw_m.1.trans (by linarith only [hbin_le, hinw_term, ht0_le, ht1_le, hsh_xy]))
          have hh2_le : hScale ^ 2 ≤ vhI.hi.toReal + sI.hi.toReal := by linarith only [hh2, hvh, hs]
          have hh3_m := DInterval.mem_sqrtChecked hh3
            (DInterval.mem_pow (DInterval.mem_add (ptFC_mem vhI.hi) (ptFC_mem sI.hi)) 3)
          have hh3_le : hScale ^ 3 ≤ h3Hi.hi.toReal := by
            have hsq_eq : Real.sqrt ((hScale ^ 2) ^ 3) = hScale ^ 3 := by
              rw [show (hScale ^ 2) ^ 3 = (hScale ^ 3) ^ 2 by ring,
                  Real.sqrt_sq (pow_nonneg hh_pos.le 3)]
            rw [← hsq_eq]
            exact (Real.sqrt_le_sqrt (pow_le_pow_left₀ (sq_nonneg hScale) hh2_le 3)).trans hh3_m.2
          have hdiv_m := DInterval.mem_divPos hh3p (ptFC_mem (SInt.maxZero raw.lo))
            (ptFC_mem h3Hi.hi)
          have hh3Hi_pos : 0 < h3Hi.hi.toReal := (DInterval.posGuard_iff h3Pt).mp hh3p
          rw [← hout_eq]
          refine hdiv_m.1.trans ?_
          rw [div_le_iff₀ hh3Hi_pos]
          exact hrawPos_le.trans (mul_le_mul_of_nonneg_left hh3_le hdDef_nn)
    · simp [hcond] at hsl
  · simp [hguard0] at hsl

theorem applyMonoSharpCutsDI_sound
    {plI puI vlI vhI sI s0I s1I : DInterval}
    {a0l l1 o0S o1S dS dCap a0Init a1Init a0Out a1Out : SInt}
    {cuts : List (Bool × SInt)}
    {p s s0 s1 hScale dDef a0 a1 : ℝ}
    (h : applyMonoSharpCutsDI plI puI vlI vhI sI s0I s1I a0l l1 o0S o1S dS dCap a0Init a1Init
          cuts = some (a0Out, a1Out))
    (hpI : p ∈ Icc plI.lo.toReal puI.hi.toReal)
    (hpl_pos : 0 ≤ plI.lo.toReal) (hpu_lt1 : puI.hi.toReal ≤ 1)
    (hvl : vlI.lo.toReal ≤ p * (1 - p)) (hvh : p * (1 - p) ≤ vhI.hi.toReal)
    (hs : s ≤ sI.hi.toReal)
    (hs0_nn : 0 ≤ s0I.lo.toReal) (hs0I : s0I.mem s0)
    (hs1_nn : 0 ≤ s1I.lo.toReal) (hs1I : s1I.mem s1)
    (hs0_supp : s0 ≤ o0S.toReal * a0) (hs1_supp : s1 ≤ o1S.toReal * a1)
    (hh_pos : 0 < hScale) (hh2 : hScale ^ 2 = p * (1 - p) + s)
    (hdDef_nn : 0 ≤ dDef) (hdDef_le : dDef ≤ dCap.toReal)
    (_ha0_nn : 0 ≤ a0) (ha1_nn : 0 ≤ a1)
    (ha0 : a0 ∈ Icc a0l.toReal a0Init.toReal) (ha1 : a1 ∈ Icc l1.toReal a1Init.toReal)
    (hsum : a0 + a1 ≤ dS.toReal)
    (hsharp : ∀ {σ : ℝ}, 1 ≤ σ → σ ≤ Real.sqrt 10 →
      bernoulliDefectSq σ p + 6 * (p * (1 - p)) * inwardConcaveF a0 a1 +
        (1 - p) * ((3 * p * (σ + 3) - (σ + 7) * a0) * s0 + (σ + 1) * s0 ^ 2 / a0) +
        p * ((3 * (1 - p) * (σ + 1) - (σ + 5) * a1) * s1 + (σ - 1) * s1 ^ 2 / a1) ≤
      dDef * hScale ^ 3) :
    a0 ∈ Icc a0l.toReal a0Out.toReal ∧ a1 ∈ Icc l1.toReal a1Out.toReal := by
  unfold applyMonoSharpCutsDI at h
  cases cuts with
  | nil =>
    injection h with h'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj h'
    exact ⟨ha0, ha1⟩
  | cons c0 cs =>
    dsimp only at h
    cases hgates : sharpGatesPosDI plI puI vlI s0I s1I o0S o1S dS with
    | false => rw [hgates] at h; cases h
    | true =>
      rw [hgates] at h; simp only [↓reduceIte] at h
      suffices haux : ∀ (cl : List (Bool × SInt)) (cA0 cA1 : SInt),
          a0 ∈ Icc a0l.toReal cA0.toReal → a1 ∈ Icc l1.toReal cA1.toReal →
          applyMonoSharpCutsAux plI puI vlI vhI sI s0I s1I a0l l1 o0S o1S dCap cA0 cA1 cl =
            some (a0Out, a1Out) →
          a0 ∈ Icc a0l.toReal a0Out.toReal ∧ a1 ∈ Icc l1.toReal a1Out.toReal by
        exact haux (c0 :: cs) a0Init a1Init ha0 ha1 h
      intro cl
      induction cl with
      | nil =>
        intro cA0 cA1 hc0 hc1 heq
        unfold applyMonoSharpCutsAux at heq
        injection heq with h'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj h'
        exact ⟨hc0, hc1⟩
      | cons hd rest ih =>
        rcases hd with ⟨isA1, mid⟩
        intro cA0 cA1 hc0 hc1 heq
        unfold applyMonoSharpCutsAux at heq
        cases isA1
        · simp only [Bool.false_eq_true, ↓reduceIte] at heq
          by_cases hord : (SInt.ble a0l mid && SInt.ble mid cA0) = true
          · simp only [hord, ↓reduceIte] at heq
            cases hsl : sharpLowerDI plI puI vlI vhI sI s0I s1I mid SInt.zero o0S o1S with
            | none => rw [hsl] at heq; cases heq
            | some vSl =>
              rw [hsl] at heq; dsimp only at heq
              cases hgt : SInt.blt dCap vSl with
              | false => rw [hgt] at heq; cases heq
              | true =>
                rw [hgt] at heq; simp only [↓reduceIte] at heq
                have ha0_mid : a0 ≤ mid.toReal := by
                  by_contra hnot
                  have hv_le := sharpGatesPosDI_and_sharpLowerDI_sound hgates hsl
                    hpI hpl_pos hpu_lt1 hvl hvh hs hs0_nn hs0I hs1_nn hs1I
                    hs0_supp hs1_supp hh_pos hh2 hdDef_nn (le_of_not_ge hnot)
                    (by rwa [SInt.toReal_zero]) hsum hsharp
                  have hv_gt := (SInt.blt_iff_toReal_lt dCap vSl).mp hgt
                  linarith
                exact ih mid cA1 ⟨hc0.1, ha0_mid⟩ hc1 heq
          · simp [hord] at heq
        · simp only [↓reduceIte] at heq
          by_cases hord : (SInt.ble l1 mid && SInt.ble mid cA1) = true
          · simp only [hord, ↓reduceIte] at heq
            cases hsl : sharpLowerDI plI puI vlI vhI sI s0I s1I a0l mid o0S o1S with
            | none => rw [hsl] at heq; cases heq
            | some vSl =>
              rw [hsl] at heq; dsimp only at heq
              cases hgt : SInt.blt dCap vSl with
              | false => rw [hgt] at heq; cases heq
              | true =>
                rw [hgt] at heq; simp only [↓reduceIte] at heq
                have ha1_mid : a1 ≤ mid.toReal := by
                  by_contra hnot
                  have hv_le := sharpGatesPosDI_and_sharpLowerDI_sound hgates hsl
                    hpI hpl_pos hpu_lt1 hvl hvh hs hs0_nn hs0I hs1_nn hs1I
                    hs0_supp hs1_supp hh_pos hh2 hdDef_nn hc0.1 (le_of_not_ge hnot) hsum hsharp
                  have hv_gt := (SInt.blt_iff_toReal_lt dCap vSl).mp hgt
                  linarith
                exact ih cA0 mid hc0 ⟨hc1.1, ha1_mid⟩ heq
          · simp [hord] at heq

/-! ## 6. Zero-Calculus Allocation Contraction Lower Bound (`allocCoefLoDI_sound`) -/

theorem allocCoefLoDI_sound {plI puI alPt o0 o1 : DInterval} {out : SInt}
    {pl pu p al o0_r o1_r : ℝ}
    (h : allocCoefLoDI plI puI alPt o0 o1 = some out)
    (hplI : plI.mem pl) (hpuI : puI.mem pu) (hp : p ∈ Icc pl pu)
    (hal : alPt.mem al) (ho0 : o0.mem o0_r) (ho1 : o1.mem o1_r) :
    out.toReal ≤ (1 - al) / ((1 - p) * o0_r) + al / (p * o1_r) := by
  unfold allocCoefLoDI at h
  dsimp only at h
  set one := DInterval.ofNat 1
  set oneSubPl := DInterval.sub one plI
  set oneSubPu := DInterval.sub one puI
  by_cases hg : (o0.posGuard && o1.posGuard && plI.posGuard && puI.posGuard &&
      oneSubPl.posGuard && oneSubPu.posGuard &&
      SInt.ble SInt.zero alPt.lo && SInt.ble alPt.hi one.lo) = true
  · simp only [hg, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    simp only [Bool.and_eq_true] at hg
    rcases hg with ⟨⟨⟨⟨⟨⟨⟨ho0_pg, ho1_pg⟩, hpl_pg⟩, hpu_pg⟩, h1pl_pg⟩, h1pu_pg⟩, hal0_b⟩, hal1_b⟩
    have ho0_pos : 0 < o0_r := DInterval.pos_of_posGuard ho0_pg ho0
    have ho1_pos : 0 < o1_r := DInterval.pos_of_posGuard ho1_pg ho1
    have hpl_lo_pos : 0 < plI.lo.toReal := (DInterval.posGuard_iff plI).mp hpl_pg
    have hpl_pos : 0 < pl := hpl_lo_pos.trans_le hplI.1
    have hp_pos : 0 < p := hpl_pos.trans_le hp.1
    have hpu_pos : 0 < pu := hp_pos.trans_le hp.2
    have h1pl_m : oneSubPl.mem (1 - pl) := by
      simpa [oneSubPl, one] using DInterval.mem_sub (DInterval.mem_ofNat 1) hplI
    have h1pu_m : oneSubPu.mem (1 - pu) := by
      simpa [oneSubPu, one] using DInterval.mem_sub (DInterval.mem_ofNat 1) hpuI
    have h1pu_lo_pos : 0 < (1 - puI.hi.toReal) := by
      have hp0 := (DInterval.posGuard_iff oneSubPu).mp h1pu_pg
      rwa [dinterval_sub_one_lo puI] at hp0
    have hpu_hi_lt1 : puI.hi.toReal < 1 := by linarith
    have hpu_lt1 : pu < 1 := hpuI.2.trans_lt hpu_hi_lt1
    have hp_lt1 : p < 1 := hp.2.trans_lt hpu_lt1
    have hpl_lt1 : pl < 1 := hp.1.trans_lt hp_lt1
    have hal0 : 0 ≤ al := by
      have hb := (SInt.ble_iff_toReal_le SInt.zero alPt.lo).mp hal0_b
      rw [SInt.toReal_zero] at hb
      exact hb.trans hal.1
    have hal1 : al ≤ 1 := by
      have hb := (SInt.ble_iff_toReal_le alPt.hi one.lo).mp hal1_b
      rw [DInterval.toReal_ofNat_lo, Nat.cast_one] at hb
      exact hal.2.trans hb
    set A := (1 - al) / o0_r
    set B := al / o1_r
    have hA_nn : 0 ≤ A := div_nonneg (sub_nonneg.mpr hal1) ho0_pos.le
    have hB_nn : 0 ≤ B := div_nonneg hal0 ho1_pos.le
    set a := DInterval.divPos (DInterval.sub one alPt) o0
    set b := DInterval.divPos alPt o1
    have ha_m : a.mem A := DInterval.mem_divPos ho0_pg
      (by simpa [one] using DInterval.mem_sub (DInterval.mem_ofNat 1) hal) ho0
    have hb_m : b.mem B := DInterval.mem_divPos ho1_pg hal ho1
    have hrhs_eq : ∀ x : ℝ, A / (1 - x) + B / x = (1 - al) / ((1 - x) * o0_r) + al / (x * o1_r) := by
      intro x; dsimp [A, B]; rw [div_div, div_div, mul_comm o0_r (1 - x), mul_comm o1_r x]
    rw [← hrhs_eq p]
    by_cases hc1 : SInt.ble (DInterval.mul b (DInterval.sq (DInterval.sub one ⟨plI.lo, plI.lo⟩))).hi
        (DInterval.mul a (DInterval.sq ⟨plI.lo, plI.lo⟩)).lo = true
    · simp only [hc1, ↓reduceIte] at h
      injection h with h'; subst h'
      have hcond1 : B * (1 - plI.lo.toReal) ^ 2 ≤ A * plI.lo.toReal ^ 2 := by
        have hm1pl : (DInterval.sub one ⟨plI.lo, plI.lo⟩).mem (1 - plI.lo.toReal) := by
          simpa [one] using DInterval.mem_sub (DInterval.mem_ofNat 1) (ptFC_mem plI.lo)
        have hmL := DInterval.mem_mul hb_m (DInterval.mem_sq hm1pl)
        have hmR := DInterval.mem_mul ha_m (DInterval.mem_sq (ptFC_mem plI.lo))
        exact hmL.2.trans (((SInt.ble_iff_toReal_le _ _).mp hc1).trans hmR.1)
      have hcond_pl : B * (1 - pl) ^ 2 ≤ A * pl ^ 2 := by
        have h1 : (1 - pl) ^ 2 ≤ (1 - plI.lo.toReal) ^ 2 :=
          pow_le_pow_left₀ (by linarith) (by linarith [hplI.1]) 2
        have h2 : plI.lo.toReal ^ 2 ≤ pl ^ 2 :=
          pow_le_pow_left₀ hpl_lo_pos.le hplI.1 2
        nlinarith
      have hmono : A / (1 - pl) + B / pl ≤ A / (1 - p) + B / p := by
        have hden : 0 < p * pl * (1 - p) * (1 - pl) :=
          mul_pos (mul_pos (mul_pos hp_pos hpl_pos) (sub_pos.mpr hp_lt1)) (sub_pos.mpr hpl_lt1)
        have hid : (A / (1 - p) + B / p) - (A / (1 - pl) + B / pl) =
            (p - pl) * (A * p * pl - B * (1 - p) * (1 - pl)) /
              (p * pl * (1 - p) * (1 - pl)) := by
          field_simp [hp_pos.ne', hpl_pos.ne', (sub_pos.mpr hp_lt1).ne',
            (sub_pos.mpr hpl_lt1).ne']
          ring
        have hbr : 0 ≤ A * p * pl - B * (1 - p) * (1 - pl) := by
          have hp1 : pl ^ 2 ≤ p * pl := by nlinarith [hp.1]
          have hp2 : (1 - p) * (1 - pl) ≤ (1 - pl) ^ 2 := by nlinarith [hp.1]
          nlinarith [mul_le_mul_of_nonneg_left hp1 hA_nn, mul_le_mul_of_nonneg_left hp2 hB_nn]
        have hnn : 0 ≤ (p - pl) * (A * p * pl - B * (1 - p) * (1 - pl)) /
            (p * pl * (1 - p) * (1 - pl)) :=
          div_nonneg (mul_nonneg (sub_nonneg.mpr hp.1) hbr) hden.le
        linarith
      have hm := DInterval.mem_add (DInterval.mem_divPos h1pl_pg ha_m h1pl_m)
        (DInterval.mem_divPos hpl_pg hb_m hplI)
      exact hm.1.trans hmono
    · simp only [hc1, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hc2 : SInt.ble (DInterval.mul a (DInterval.sq ⟨puI.hi, puI.hi⟩)).hi
          (DInterval.mul b (DInterval.sq (DInterval.sub one ⟨puI.hi, puI.hi⟩))).lo = true
      · simp only [hc2, ↓reduceIte] at h
        injection h with h'; subst h'
        have hcond2 : A * puI.hi.toReal ^ 2 ≤ B * (1 - puI.hi.toReal) ^ 2 := by
          have hm1pu : (DInterval.sub one ⟨puI.hi, puI.hi⟩).mem (1 - puI.hi.toReal) := by
            simpa [one] using DInterval.mem_sub (DInterval.mem_ofNat 1) (ptFC_mem puI.hi)
          have hmL := DInterval.mem_mul ha_m (DInterval.mem_sq (ptFC_mem puI.hi))
          have hmR := DInterval.mem_mul hb_m (DInterval.mem_sq hm1pu)
          exact hmL.2.trans (((SInt.ble_iff_toReal_le _ _).mp hc2).trans hmR.1)
        have hcond_pu : A * pu ^ 2 ≤ B * (1 - pu) ^ 2 := by
          have h1 : pu ^ 2 ≤ puI.hi.toReal ^ 2 :=
            pow_le_pow_left₀ hpu_pos.le hpuI.2 2
          have h2 : (1 - puI.hi.toReal) ^ 2 ≤ (1 - pu) ^ 2 :=
            pow_le_pow_left₀ h1pu_lo_pos.le (by linarith [hpuI.2]) 2
          nlinarith
        have hmono : A / (1 - pu) + B / pu ≤ A / (1 - p) + B / p := by
          have hden : 0 < p * pu * (1 - p) * (1 - pu) :=
            mul_pos (mul_pos (mul_pos hp_pos hpu_pos) (sub_pos.mpr hp_lt1)) (sub_pos.mpr hpu_lt1)
          have hid : (A / (1 - p) + B / p) - (A / (1 - pu) + B / pu) =
              (pu - p) * (B * (1 - p) * (1 - pu) - A * p * pu) /
                (p * pu * (1 - p) * (1 - pu)) := by
            field_simp [hp_pos.ne', hpu_pos.ne', (sub_pos.mpr hp_lt1).ne',
              (sub_pos.mpr hpu_lt1).ne']
            ring
          have hbr : 0 ≤ B * (1 - p) * (1 - pu) - A * p * pu := by
            have hp1 : p * pu ≤ pu ^ 2 := by nlinarith [hp.2]
            have hp2 : (1 - pu) ^ 2 ≤ (1 - p) * (1 - pu) := by nlinarith [hp.2]
            nlinarith [mul_le_mul_of_nonneg_left hp1 hA_nn, mul_le_mul_of_nonneg_left hp2 hB_nn]
          have hnn : 0 ≤ (pu - p) * (B * (1 - p) * (1 - pu) - A * p * pu) /
              (p * pu * (1 - p) * (1 - pu)) :=
            div_nonneg (mul_nonneg (sub_nonneg.mpr hp.2) hbr) hden.le
          linarith
        have hm := DInterval.mem_add (DInterval.mem_divPos h1pu_pg ha_m h1pu_m)
          (DInterval.mem_divPos hpu_pg hb_m hpuI)
        exact hm.1.trans hmono
      · simp only [hc2, Bool.false_eq_true, ↓reduceIte] at h
        cases hsr : DInterval.sqrtChecked (DInterval.mul a b) with
        | none => rw [hsr] at h; cases h
        | some sr =>
          rw [hsr] at h; injection h with h'; subst h'
          have hsr_m := DInterval.mem_sqrtChecked hsr (DInterval.mem_mul ha_m hb_m)
          have hm := DInterval.mem_add (DInterval.mem_add ha_m hb_m)
            (DInterval.mem_mulNat 2 (ptFC_mem sr.lo))
          rw [Nat.cast_ofNat] at hm
          have hamgm : A + B + 2 * Real.sqrt (A * B) ≤ A / (1 - p) + B / p := by
            set uA := Real.sqrt A
            set uB := Real.sqrt B
            have huA2 : uA ^ 2 = A := Real.sq_sqrt hA_nn
            have huB2 : uB ^ 2 = B := Real.sq_sqrt hB_nn
            have hsr_mul : Real.sqrt (A * B) = uA * uB := Real.sqrt_mul hA_nn B
            rw [hsr_mul, ← huA2, ← huB2]
            have hden : 0 < p * (1 - p) := mul_pos hp_pos (sub_pos.mpr hp_lt1)
            have hid : (uA ^ 2 / (1 - p) + uB ^ 2 / p) - (uA ^ 2 + uB ^ 2 + 2 * (uA * uB)) =
                (uA * p - uB * (1 - p)) ^ 2 / (p * (1 - p)) := by
              field_simp [hp_pos.ne', (sub_pos.mpr hp_lt1).ne']; ring
            have hnn : 0 ≤ (uA * p - uB * (1 - p)) ^ 2 / (p * (1 - p)) :=
              div_nonneg (sq_nonneg _) hden.le
            linarith
          exact hm.1.trans ((by linarith [hsr_m.1] : _ ≤ A + B + 2 * Real.sqrt (A * B)).trans hamgm)
  · simp [hg] at h

end IrreducibleHelpers

end BerryEsseen

end
