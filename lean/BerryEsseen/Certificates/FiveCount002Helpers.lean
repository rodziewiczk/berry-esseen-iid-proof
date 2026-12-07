module

public import BerryEsseen.Certificates.FiveCount002Defs
public import BerryEsseen.Certificates.Bernstein
public import BerryEsseen.Probability.FiveToNineCountBounds
public import BerryEsseen.Analysis.GapPotentialAndCentralRect

/-!
# Interval & Analytic Soundness Helpers for `n5.count-002` (`FiveCount002Helpers`)

Proves real soundness for all pure `SRat` / `SInt` / `DInterval` building blocks defined in
`BerryEsseen.Certificates.FiveCount002Defs`:
1. `SRat` exact order/equality & `DInterval.ofSRat` enclosure, `SInt.absVal`,
2. `expPos64Checked`, `expHiChecked`, `sigma10DI`, `sqrt5DI`, `quarticKDI`, `normalLowerDI`,
3. `bernstein4BoundsDI` (plus affine degree-4 Bernstein identity), `binom5MassBoundsDI`,
4. `inwardMinDI`, `boxSharpLowerDI`, `applySharpCutsDI`, `quadraticCapPanel039DI`,
   `boundedCubicLoDI`, `cubicUpperHiDI`, `concave4DI`,
5. `oneSidedMgfM_le_bennett`, `maxMgfHiDI`, `incomingPerCount5DI`, `centeredBinomGauss5DI`,
6. `dualAccumDI`, `checkDualEmptyDI`, `evalDualLinearHiDI`, asymmetric outward sign-noise bounds,
   and central-gap width lower bounds.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators

namespace BerryEsseen

/-! ## 1. `SRat`, `SInt.absVal`, Transcendentals, Constants, and `normalLowerDI` -/

theorem SRat.den_pos_of_valid {q : SRat} (hq : q.valid = true) :
    (0 : ℝ) < (q.den : ℝ) := by
  unfold SRat.valid at hq
  exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_of_ble_eq_true hq)

theorem SRat.toReal_ofURat (q : URat) : (SRat.ofURat q).toReal = q.toReal := by
  simp [SRat.ofURat, SRat.toReal, URat.toReal]

private theorem pt_mem (s : SInt) : (⟨s, s⟩ : DInterval).mem s.toReal := ⟨le_rfl, le_rfl⟩

theorem SRat.toReal_eq_of_eqVal {a b : SRat}
    (ha : a.valid = true) (hb : b.valid = true) (hab : a.eqVal b = true) :
    a.toReal = b.toReal := by
  unfold SRat.eqVal at hab
  by_cases hz : (Nat.beq a.num 0 && Nat.beq b.num 0) = true
  · rw [Bool.and_eq_true] at hz
    have ha0 : a.num = 0 := Nat.eq_of_beq_eq_true hz.1
    have hb0 : b.num = 0 := Nat.eq_of_beq_eq_true hz.2
    simp [SRat.toReal, ha0, hb0]
  · simp only [hz, Bool.false_eq_true, ↓reduceIte] at hab
    by_cases hneg : Bool.beq a.neg b.neg = true
    · simp only [hneg, ↓reduceIte] at hab
      have hnegeq : a.neg = b.neg := by
        cases han : a.neg <;> cases hbn : b.neg <;> simp [han, hbn, Bool.beq] at hneg ⊢
      have hu : URat.eqVal ⟨a.num, a.den⟩ ⟨b.num, b.den⟩ = true := hab
      have hval := URat.toReal_eq_of_eqVal (a := ⟨a.num, a.den⟩) (b := ⟨b.num, b.den⟩) ha hb hu
      unfold URat.toReal at hval
      simp only [SRat.toReal, hnegeq, hval]
    · simp [hneg] at hab

theorem SRat.toReal_le_of_leVal {a b : SRat}
    (ha : a.valid = true) (hb : b.valid = true) (hab : a.leVal b = true) :
    a.toReal ≤ b.toReal := by
  unfold SRat.leVal at hab
  by_cases hz : (Nat.beq a.num 0 && Nat.beq b.num 0) = true
  · rw [Bool.and_eq_true] at hz
    simp [SRat.toReal, Nat.eq_of_beq_eq_true hz.1, Nat.eq_of_beq_eq_true hz.2]
  · simp only [hz, Bool.false_eq_true, ↓reduceIte] at hab
    cases han : a.neg <;> cases hbn : b.neg
    · simp only [han, hbn, Bool.false_eq_true, ↓reduceIte] at hab
      have hle := URat.toReal_le_of_leVal (a := ⟨a.num, a.den⟩) (b := ⟨b.num, b.den⟩) ha hb hab
      simpa [SRat.toReal, han, hbn, URat.toReal] using hle
    · simp only [han, hbn, Bool.false_eq_true, ↓reduceIte] at hab
    · simp only [SRat.toReal, han, hbn, Bool.false_eq_true, ↓reduceIte]
      have ha_nn : (0 : ℝ) ≤ (a.num : ℝ) / (a.den : ℝ) := by positivity
      have hb_nn : (0 : ℝ) ≤ (b.num : ℝ) / (b.den : ℝ) := by positivity
      linarith
    · simp only [han, hbn, ↓reduceIte] at hab
      have hle := URat.toReal_le_of_leVal (a := ⟨b.num, b.den⟩) (b := ⟨a.num, a.den⟩) hb ha hab
      unfold URat.toReal at hle
      simp only [SRat.toReal, han, hbn, ↓reduceIte]
      linarith

theorem SRat.leVal_of_toReal_le {a b : SRat}
    (ha : a.valid = true) (hb : b.valid = true) (hle : a.toReal ≤ b.toReal) :
    a.leVal b = true := by
  unfold SRat.leVal
  by_cases hz : (Nat.beq a.num 0 && Nat.beq b.num 0) = true
  · simp [hz]
  · simp only [hz, Bool.false_eq_true, ↓reduceIte]
    have had : 0 < (a.den : ℝ) := a.den_pos_of_valid ha
    have hbd : 0 < (b.den : ℝ) := b.den_pos_of_valid hb
    cases han : a.neg <;> cases hbn : b.neg <;>
      simp only [SRat.toReal, han, hbn, Bool.false_eq_true, ↓reduceIte] at hle ⊢
    · have hmul : (a.num : ℝ) * (b.den : ℝ) ≤ (b.num : ℝ) * (a.den : ℝ) :=
        (div_le_div_iff₀ had hbd).mp hle
      have hnat : a.num * b.den ≤ b.num * a.den := by exact_mod_cast hmul
      exact Nat.ble_eq_true_of_le hnat
    · have ha_nn : (0 : ℝ) ≤ (a.num : ℝ) / (a.den : ℝ) := by positivity
      have hb_nn : (0 : ℝ) ≤ (b.num : ℝ) / (b.den : ℝ) := by positivity
      have ha0_r : (a.num : ℝ) / (a.den : ℝ) = 0 := by linarith
      have hb0_r : (b.num : ℝ) / (b.den : ℝ) = 0 := by linarith
      have ha0 : a.num = 0 := by
        have : (a.num : ℝ) = 0 := (div_eq_zero_iff.mp ha0_r).resolve_right had.ne'
        exact_mod_cast this
      have hb0 : b.num = 0 := by
        have : (b.num : ℝ) = 0 := (div_eq_zero_iff.mp hb0_r).resolve_right hbd.ne'
        exact_mod_cast this
      exfalso; apply hz; simp [ha0, hb0]
    · have hmul : (b.num : ℝ) * (a.den : ℝ) ≤ (a.num : ℝ) * (b.den : ℝ) :=
        (div_le_div_iff₀ hbd had).mp (by linarith)
      have hnat : b.num * a.den ≤ a.num * b.den := by exact_mod_cast hmul
      exact Nat.ble_eq_true_of_le hnat

theorem SRat.toReal_lt_of_ltVal {a b : SRat}
    (ha : a.valid = true) (hb : b.valid = true) (hab : a.ltVal b = true) :
    a.toReal < b.toReal := by
  unfold SRat.ltVal at hab
  apply lt_of_not_ge
  intro hge
  have hle := SRat.leVal_of_toReal_le hb ha hge
  rw [hle] at hab
  exact Bool.false_ne_true hab

theorem DInterval.mem_ofSRat {q : SRat} (hq : q.valid = true) :
    (DInterval.ofSRat q).mem q.toReal := by
  unfold DInterval.ofSRat SRat.toReal
  have hu := DInterval.mem_ofURat (q := ⟨q.num, q.den⟩) hq
  unfold URat.toReal at hu
  cases q.neg
  · simpa using hu
  · simpa using DInterval.mem_neg hu

theorem SInt.toReal_absVal (a : SInt) : (SInt.absVal a).toReal = |a.toReal| := by
  rcases a with ⟨neg, mag⟩
  unfold SInt.absVal SInt.toReal SInt.toInt
  have hG : (0 : ℝ) < (prawitzGridScale : ℝ) := prawitzGridScale_pos
  cases neg
  · simp only [Bool.false_eq_true, ↓reduceIte, Int.cast_natCast]
    rw [abs_of_nonneg (by positivity)]
  · rcases mag with _ | m
    · simp
    · simp only [Bool.false_eq_true, ↓reduceIte, Int.cast_neg,
        Int.cast_natCast, neg_div, abs_neg]
      rw [abs_of_nonneg (by positivity)]

theorem mem_expPos64Checked {uI out : DInterval} {u : ℝ}
    (h : expPos64Checked uI = some out) (hu : uI.mem u) :
    out.mem (Real.exp u) := by
  unfold expPos64Checked at h
  cases he : DInterval.expNegUnitChecked (DInterval.divNat uI 64) with
  | none => rw [he] at h; simp at h
  | some eNeg =>
    rw [he] at h
    dsimp only at h
    cases hp : eNeg.posGuard with
    | false => rw [hp] at h; simp at h
    | true =>
      rw [hp] at h
      simp only [↓reduceIte, forceCountDI_eq, Option.some.injEq] at h
      subst h
      have hdiv : (DInterval.divNat uI 64).mem (u / 64) :=
        DInterval.mem_divNat hu (by decide)
      have heNeg := DInterval.mem_expNegUnitChecked he hdiv
      have hinv := DInterval.mem_invPos hp heNeg
      have hexp1 : 1 / Real.exp (-(u / 64)) = Real.exp (u / 64) := by
        rw [Real.exp_neg, one_div, inv_inv]
      rw [hexp1] at hinv
      have h64 := DInterval.mem_sq (DInterval.mem_sq (DInterval.mem_sq
        (DInterval.mem_sq (DInterval.mem_sq (DInterval.mem_sq hinv)))))
      have hexp64 :
          ((((((Real.exp (u / 64) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) = Real.exp u := by
        rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← Real.exp_nat_mul]
        exact congrArg Real.exp (by push_cast; ring)
      rwa [hexp64] at h64

theorem expHiChecked_sound {xI : DInterval} {out : SInt} {x : ℝ}
    (h : expHiChecked xI = some out) (hx : xI.mem x) :
    Real.exp x ≤ out.toReal := by
  have hmono : Real.exp x ≤ Real.exp xI.hi.toReal := Real.exp_le_exp.mpr hx.2
  refine hmono.trans ?_
  unfold expHiChecked at h
  dsimp only at h
  have hpt : (⟨xI.hi, xI.hi⟩ : DInterval).mem xI.hi.toReal := pt_mem xI.hi
  cases hb : SInt.ble SInt.zero xI.hi with
  | true =>
    rw [hb] at h
    simp only [↓reduceIte] at h
    cases hp : expPos64Checked ⟨xI.hi, xI.hi⟩ with
    | none => rw [hp] at h; simp at h
    | some e =>
      rw [hp] at h; injection h with h'; subst h'
      exact (mem_expPos64Checked hp hpt).2
  | false =>
    rw [hb] at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    set negPt : DInterval := ⟨SInt.negate xI.hi, SInt.negate xI.hi⟩
    cases hn : expNeg64Checked negPt with
    | none => rw [hn] at h; simp at h
    | some e =>
      rw [hn] at h; injection h with h'; subst h'
      have hn_mem : negPt.mem (-xI.hi.toReal) := by
        unfold DInterval.mem; dsimp [negPt]; rw [SInt.toReal_negate]; exact ⟨le_rfl, le_rfl⟩
      have he := mem_expNeg64Checked hn hn_mem
      simpa only [neg_neg] using he.2

theorem mem_sigma10DI : sigma10DI.mem (Real.sqrt 10) := by
  have h : DInterval.sqrtChecked (DInterval.ofNat 10) = some sigma10DI := by
    prawitz_kernel_eq_rfl
  exact DInterval.mem_sqrtChecked h (DInterval.mem_ofNat 10)

theorem sigma10DI_lo_gt_one : 1 < sigma10DI.lo.toReal := by
  have hb : SInt.blt (DInterval.ofNat 1).hi sigma10DI.lo = true := by prawitz_kernel_rfl
  have hlt := (SInt.blt_iff_toReal_lt _ _).mp hb
  rwa [DInterval.toReal_ofNat_hi, Nat.cast_one] at hlt

theorem mem_sqrt5DI : sqrt5DI.mem (Real.sqrt 5) := by
  have h : DInterval.sqrtChecked (DInterval.ofNat 5) = some sqrt5DI := by
    prawitz_kernel_eq_rfl
  exact DInterval.mem_sqrtChecked h (DInterval.mem_ofNat 5)

theorem mem_quarticKDI : quarticKDI.mem outgoingQuarticK := by
  unfold quarticKDI outgoingQuarticK
  cases h3 : DInterval.sqrtChecked (DInterval.ofNat 3) with
  | none =>
    exfalso
    have his : (DInterval.sqrtChecked (DInterval.ofNat 3)).isSome = true := by
      prawitz_kernel_rfl
    rw [h3] at his; simp at his
  | some s3 =>
    have hs3 := DInterval.mem_sqrtChecked h3 (DInterval.mem_ofNat 3)
    have h94 : (DInterval.ofURat ⟨9, 4⟩).mem (9 / 4 : ℝ) := by
      have hm := DInterval.mem_ofURat (q := ⟨9, 4⟩) (by decide)
      unfold URat.toReal at hm; norm_num at hm; exact hm
    exact DInterval.mem_add h94 (DInterval.mem_divNat (DInterval.mem_mulNat 3 hs3) (by decide))

theorem normalLowerDI_sound {numI denI : DInterval} {out : SInt} {num den : ℝ}
    (h : normalLowerDI numI denI = some out) (hnum : numI.mem num) (hden : denI.mem den) :
    out.toReal ≤ gaussianCDF (num / Real.sqrt den) := by
  unfold normalLowerDI at h
  cases hsr : DInterval.sqrtChecked denI with
  | none => rw [hsr] at h; simp at h
  | some sr =>
    rw [hsr] at h; dsimp only at h
    cases hpos : sr.posGuard with
    | false => rw [hpos] at h; simp at h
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
        | false => rw [hhi_p] at h; simp at h
        | true =>
          rw [hhi_p] at h; simp only [↓reduceIte] at h
          set u := DInterval.divPos ⟨numI.lo, numI.lo⟩ srHiPt
          set uLo := SInt.maxZero u.lo
          cases hc : gaussCDFNonnegChecked ⟨uLo, uLo⟩ with
          | none => rw [hc] at h; simp at h
          | some c =>
            rw [hc] at h; injection h with h'; subst h'
            have hn_lo_nn : 0 ≤ numI.lo.toReal := by
              have hb := (SInt.ble_iff_toReal_le SInt.zero numI.lo).mp hn0
              rwa [SInt.toReal_zero] at hb
            have hu_mem : u.mem (numI.lo.toReal / sr.hi.toReal) :=
              DInterval.mem_divPos hhi_p (pt_mem numI.lo) (pt_mem sr.hi)
            have huLo_le : uLo.toReal ≤ num / Real.sqrt den := by
              dsimp [uLo]; rw [SInt.toReal_maxZero]
              have hq1 : numI.lo.toReal / sr.hi.toReal ≤ numI.lo.toReal / Real.sqrt den :=
                div_le_div_of_nonneg_left hn_lo_nn hsqrt_pos hsr_mem.2
              have hq2 : numI.lo.toReal / Real.sqrt den ≤ num / Real.sqrt den :=
                div_le_div_of_nonneg_right hnum.1 hsqrt_pos.le
              exact max_le (div_nonneg (hn_lo_nn.trans hnum.1) hsqrt_pos.le)
                (hu_mem.1.trans (hq1.trans hq2))
            have hc_mem := mem_gaussCDFNonnegChecked hc (pt_mem uLo)
            exact hc_mem.1.trans (gaussianCDF_mono huLo_le)
      | false =>
        rw [hn0] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
        set negLo := SInt.negate numI.lo
        set u := DInterval.divPos ⟨negLo, negLo⟩ ⟨sr.lo, sr.lo⟩
        cases hc : gaussCDFNonnegChecked ⟨u.hi, u.hi⟩ with
        | none => rw [hc] at h; simp at h
        | some c =>
          rw [hc] at h; injection h with h'; subst h'
          have hn_lt : numI.lo.toReal < 0 := by
            apply lt_of_not_ge
            intro hge
            have hb : SInt.ble SInt.zero numI.lo = true :=
              (SInt.ble_iff_toReal_le SInt.zero numI.lo).mpr (by rwa [SInt.toReal_zero])
            rw [hb] at hn0; exact Bool.false_ne_true hn0.symm
          have hneg_pos : 0 < negLo.toReal := by
            dsimp [negLo]; rw [SInt.toReal_negate]; linarith
          have hsrLoPt_pos : (⟨sr.lo, sr.lo⟩ : DInterval).posGuard = true := hpos
          have hu_mem : u.mem (negLo.toReal / sr.lo.toReal) :=
            DInterval.mem_divPos hsrLoPt_pos (pt_mem negLo) (pt_mem sr.lo)
          have hc_mem := mem_gaussCDFNonnegChecked hc (pt_mem u.hi)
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
            have hneg := gaussianCDF_neg (-(num / Real.sqrt den))
            simpa only [neg_neg] using hneg
          linarith [hsub.1, hid, hphi_le]

/-! ## 2. Degree-4 Bernstein, Binomial Masses, and Inward Concave Minimum -/

theorem bernstein4_affine_sum (A B ul uh t : ℝ) :
    (∑ i : Fin 5, (A + B * (ul + (i.val : ℝ) / 4 * (uh - ul))) * bernsteinBasis 4 i.val t) =
      A + B * (ul + t * (uh - ul)) := by
  rw [Fin.sum_univ_five]
  unfold bernsteinBasis
  norm_num [Nat.choose]
  ring

theorem bernstein4BoundsDI_sound {c : Coeffs5DI} {ulI uhI : DInterval}
    {c0 c1 c2 c3 c4 ul uh : ℝ}
    (hc0 : c.c0.mem c0) (hc1 : c.c1.mem c1) (hc2 : c.c2.mem c2)
    (hc3 : c.c3.mem c3) (hc4 : c.c4.mem c4)
    (hul : ulI.mem ul) (huh : uhI.mem uh) :
    ∃ bReal : Fin 5 → ℝ,
      (∀ i : Fin 5,
        (bernstein4BoundsDI c ulI uhI).1.toReal ≤ bReal i ∧
          bReal i ≤ ((bernstein4BoundsDI c ulI uhI).2.get i.val).toReal) ∧
      (∀ t : ℝ, (∑ i : Fin 5, bReal i * bernsteinBasis 4 i.val t) =
        c0 + c1 * (ul + t * (uh - ul)) + c2 * (ul + t * (uh - ul)) ^ 2 +
          c3 * (ul + t * (uh - ul)) ^ 3 + c4 * (ul + t * (uh - ul)) ^ 4) ∧
      (∀ x ∈ Icc ul uh,
        (bernstein4BoundsDI c ulI uhI).1.toReal ≤
          c0 + c1 * x + c2 * x ^ 2 + c3 * x ^ 3 + c4 * x ^ 4) := by
  set w := uh - ul
  have hw := DInterval.mem_sub huh hul
  have hw2 := DInterval.mem_sq hw
  have hw3 : (DInterval.mul (DInterval.sq (DInterval.sub uhI ulI)) (DInterval.sub uhI ulI)).mem (w ^ 3) := by
    have h := DInterval.mem_mul hw2 hw
    convert h using 1; ring
  have hw4 : (DInterval.sq (DInterval.sq (DInterval.sub uhI ulI))).mem (w ^ 4) := by
    have h := DInterval.mem_sq hw2
    convert h using 1; ring
  have hu2 := DInterval.mem_sq hul
  have hu3 : (DInterval.mul (DInterval.sq ulI) ulI).mem (ul ^ 3) := by
    have h := DInterval.mem_mul hu2 hul
    convert h using 1; ring
  have hu4 : (DInterval.sq (DInterval.sq ulI)).mem (ul ^ 4) := by
    have h := DInterval.mem_sq hu2
    convert h using 1; ring
  set a0r := c0 + c1 * ul + c2 * ul ^ 2 + c3 * ul ^ 3 + c4 * ul ^ 4
  set a1r := w * (c1 + 2 * (c2 * ul) + 3 * (c3 * ul ^ 2) + 4 * (c4 * ul ^ 3))
  set a2r := w ^ 2 * (c2 + 3 * (c3 * ul) + 6 * (c4 * ul ^ 2))
  set a3r := w ^ 3 * (c3 + 4 * (c4 * ul))
  set a4r := w ^ 4 * c4
  have ha0 : (DInterval.add
      (DInterval.add (DInterval.add (DInterval.add c.c0 (DInterval.mul c.c1 ulI))
        (DInterval.mul c.c2 (DInterval.sq ulI))) (DInterval.mul c.c3 (DInterval.mul (DInterval.sq ulI) ulI)))
      (DInterval.mul c.c4 (DInterval.sq (DInterval.sq ulI)))).mem a0r :=
    DInterval.mem_add
      (DInterval.mem_add (DInterval.mem_add (DInterval.mem_add hc0 (DInterval.mem_mul hc1 hul))
        (DInterval.mem_mul hc2 hu2)) (DInterval.mem_mul hc3 hu3)) (DInterval.mem_mul hc4 hu4)
  have ha1 : (DInterval.mul (DInterval.sub uhI ulI)
      (DInterval.add (DInterval.add (DInterval.add c.c1
        (DInterval.mulNat 2 (DInterval.mul c.c2 ulI)))
        (DInterval.mulNat 3 (DInterval.mul c.c3 (DInterval.sq ulI))))
        (DInterval.mulNat 4 (DInterval.mul c.c4 (DInterval.mul (DInterval.sq ulI) ulI))))).mem a1r := by
    simpa only [a1r, Nat.cast_ofNat] using DInterval.mem_mul hw
      (DInterval.mem_add (DInterval.mem_add (DInterval.mem_add hc1
        (DInterval.mem_mulNat 2 (DInterval.mem_mul hc2 hul)))
        (DInterval.mem_mulNat 3 (DInterval.mem_mul hc3 hu2)))
        (DInterval.mem_mulNat 4 (DInterval.mem_mul hc4 hu3)))
  have ha2 : (DInterval.mul (DInterval.sq (DInterval.sub uhI ulI))
      (DInterval.add (DInterval.add c.c2 (DInterval.mulNat 3 (DInterval.mul c.c3 ulI)))
        (DInterval.mulNat 6 (DInterval.mul c.c4 (DInterval.sq ulI))))).mem a2r := by
    simpa only [a2r, Nat.cast_ofNat] using DInterval.mem_mul hw2
      (DInterval.mem_add (DInterval.mem_add hc2
        (DInterval.mem_mulNat 3 (DInterval.mem_mul hc3 hul)))
        (DInterval.mem_mulNat 6 (DInterval.mem_mul hc4 hu2)))
  have ha3 : (DInterval.mul (DInterval.mul (DInterval.sq (DInterval.sub uhI ulI)) (DInterval.sub uhI ulI))
      (DInterval.add c.c3 (DInterval.mulNat 4 (DInterval.mul c.c4 ulI)))).mem a3r := by
    simpa only [a3r, Nat.cast_ofNat] using DInterval.mem_mul hw3
      (DInterval.mem_add hc3 (DInterval.mem_mulNat 4 (DInterval.mem_mul hc4 hul)))
  have ha4 : (DInterval.mul (DInterval.sq (DInterval.sq (DInterval.sub uhI ulI))) c.c4).mem a4r :=
    DInterval.mem_mul hw4 hc4
  have hb0 := ha0
  have hb1 := DInterval.mem_add ha0 (DInterval.mem_divNat ha1 (by decide : 1 ≤ 4))
  have hb2 := DInterval.mem_add (DInterval.mem_add ha0 (DInterval.mem_divNat ha1 (by decide : 1 ≤ 2)))
    (DInterval.mem_divNat ha2 (by decide : 1 ≤ 6))
  have hb3 := DInterval.mem_add
    (DInterval.mem_add (DInterval.mem_add ha0
      (DInterval.mem_divNat (DInterval.mem_mulNat 3 ha1) (by decide : 1 ≤ 4)))
      (DInterval.mem_divNat ha2 (by decide : 1 ≤ 2)))
    (DInterval.mem_divNat ha3 (by decide : 1 ≤ 4))
  have hb4 := DInterval.mem_add (DInterval.mem_add (DInterval.mem_add (DInterval.mem_add ha0 ha1) ha2) ha3) ha4
  let bReal : Fin 5 → ℝ
    | ⟨0, _⟩ => a0r
    | ⟨1, _⟩ => a0r + a1r / 4
    | ⟨2, _⟩ => a0r + a1r / 2 + a2r / 6
    | ⟨3, _⟩ => a0r + (3 : ℝ) * a1r / 4 + a2r / 2 + a3r / 4
    | ⟨_ + 4, _⟩ => a0r + a1r + a2r + a3r + a4r
  have hpoly : ∀ t : ℝ, (∑ i : Fin 5, bReal i * bernsteinBasis 4 i.val t) =
      c0 + c1 * (ul + t * (uh - ul)) + c2 * (ul + t * (uh - ul)) ^ 2 +
        c3 * (ul + t * (uh - ul)) ^ 3 + c4 * (ul + t * (uh - ul)) ^ 4 := by
    intro t
    rw [Fin.sum_univ_five]
    dsimp [bReal, a0r, a1r, a2r, a3r, a4r, w]
    unfold bernsteinBasis
    norm_num [Nat.choose]
    ring
  have hb_bnds : ∀ i : Fin 5,
      (bernstein4BoundsDI c ulI uhI).1.toReal ≤ bReal i ∧
        bReal i ≤ ((bernstein4BoundsDI c ulI uhI).2.get i.val).toReal := by
    intro i
    unfold bernstein4BoundsDI
    dsimp only
    simp only [SInt.toReal_min]
    fin_cases i
    · refine ⟨(min_le_left _ _).trans ((min_le_left _ _).trans ((min_le_left _ _).trans
        ((min_le_left _ _).trans hb0.1))), hb0.2⟩
    · refine ⟨(min_le_left _ _).trans ((min_le_left _ _).trans ((min_le_left _ _).trans
        ((min_le_right _ _).trans ?_))), ?_⟩
      · simpa [bReal] using hb1.1
      · simpa [bReal, Coeffs5SInt.get] using hb1.2
    · refine ⟨(min_le_left _ _).trans ((min_le_left _ _).trans
        ((min_le_right _ _).trans ?_)), ?_⟩
      · simpa [bReal] using hb2.1
      · simpa [bReal, Coeffs5SInt.get] using hb2.2
    · refine ⟨(min_le_left _ _).trans ((min_le_right _ _).trans ?_), ?_⟩
      · simpa [bReal] using hb3.1
      · simpa [bReal, Coeffs5SInt.get] using hb3.2
    · refine ⟨(min_le_right _ _).trans ?_, ?_⟩
      · simpa [bReal] using hb4.1
      · simpa [bReal, Coeffs5SInt.get] using hb4.2
  refine ⟨bReal, hb_bnds, hpoly, ?_⟩
  intro x hx
  rcases eq_or_lt_of_le (hx.1.trans hx.2) with heq | hlt
  · have hxeq : x = ul := by linarith [hx.1, hx.2]
    subst hxeq
    have h0 := hpoly 0
    simp only [zero_mul, add_zero] at h0
    rw [← h0]
    have hexp := bernsteinExpansion_ge_of_forall_ge (d := 4) (b := bReal)
      (fun i => (hb_bnds i).1) (t := 0) ⟨le_rfl, zero_le_one⟩
    simpa [bernsteinExpansion] using hexp
  · have hpos : 0 < uh - ul := sub_pos.mpr hlt
    set t := (x - ul) / (uh - ul)
    have ht : t ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.mpr hx.1) hpos.le, (div_le_one hpos).mpr (by linarith [hx.2])⟩
    have hxt : ul + t * (uh - ul) = x := by dsimp [t]; field_simp [hpos.ne']; ring
    have ht_eq := hpoly t
    rw [hxt] at ht_eq
    rw [← ht_eq]
    have hexp := bernsteinExpansion_ge_of_forall_ge (d := 4) (b := bReal)
      (fun i => (hb_bnds i).1) ht
    simpa [bernsteinExpansion] using hexp

theorem mem_binom5TermDI {pI : DInterval} {p : ℝ} (hp : pI.mem p) (j : Nat) :
    (binom5TermDI pI j).mem (signBinomWeight 5 p j) := by
  unfold binom5TermDI signBinomWeight
  have h1 := DInterval.mem_sub (DInterval.mem_ofNat 1) hp
  rw [Nat.cast_one] at h1
  have hm := DInterval.mem_mulNat (Nat.choose 5 j)
    (DInterval.mem_mul (DInterval.mem_pow hp j) (DInterval.mem_pow h1 (5 - j)))
  change (DInterval.mulNat (Nat.choose 5 j)
    ((pI.pow j).mul (((DInterval.ofNat 1).sub pI).pow (5 - j)))).mem _
  simpa only [mul_assoc] using hm

theorem binom5MassBoundsDI_sound {pl pu : URat} {p : ℝ} {j : Nat}
    (hpl : pl.valid = true) (hpu : pu.valid = true)
    (hpu_le : pu.toReal ≤ 1) (hp : p ∈ Icc pl.toReal pu.toReal) (hj : j ≤ 5) :
    (binom5MassBoundsDI pl pu j).1.toReal ≤ signBinomWeight 5 p j ∧
      signBinomWeight 5 p j ≤ (binom5MassBoundsDI pl pu j).2.toReal := by
  unfold binom5MassBoundsDI
  have hva := mem_binom5TermDI (DInterval.mem_ofURat hpl) j
  have hvb := mem_binom5TermDI (DInterval.mem_ofURat hpu) j
  have hlo : (SInt.min (binom5TermDI (DInterval.ofURat pl) j).lo
      (binom5TermDI (DInterval.ofURat pu) j).lo).toReal ≤ signBinomWeight 5 p j := by
    rw [SInt.toReal_min]
    exact (min_le_min hva.1 hvb.1).trans
      (binomial_term_ge_min_endpoints hj pl.toReal_nonneg hpu_le hp)
  refine ⟨hlo, ?_⟩
  have hmode := binomial_term_le_mode_or_endpoints (by decide : 0 < 5) hj pl.toReal_nonneg hpu_le hp
  set hi0 := SInt.max (binom5TermDI (DInterval.ofURat pl) j).hi
    (binom5TermDI (DInterval.ofURat pu) j).hi
  have hmax0 : max (signBinomWeight 5 pl.toReal j) (signBinomWeight 5 pu.toReal j) ≤ hi0.toReal := by
    dsimp [hi0]; rw [SInt.toReal_max]; exact max_le_max hva.2 hvb.2
  by_cases hcond : (URat.leVal pl ⟨j, 5⟩ && URat.leVal ⟨j, 5⟩ pu) = true
  · simp only [hcond, ↓reduceIte]
    rw [SInt.toReal_max hi0]
    have hvm := mem_binom5TermDI (DInterval.mem_ofURat (q := ⟨j, 5⟩) rfl) j
    have hm_eq : (⟨j, 5⟩ : URat).toReal = (j : ℝ) / ((5 : ℕ) : ℝ) := rfl
    rw [hm_eq] at hvm
    split_ifs at hmode with hm_in
    · exact hmode.trans (hvm.2.trans (le_max_right _ _))
    · exact hmode.trans (hmax0.trans (le_max_left _ _))
  · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    have hnot_in : ¬ ((j : ℝ) / ((5 : ℕ) : ℝ) ∈ Icc pl.toReal pu.toReal) := by
      rintro ⟨h1, h2⟩
      apply hcond
      rw [Bool.and_eq_true]
      have hm1 : pl.num * 5 ≤ j * pl.den := by
        have hd := pl.den_pos_of_valid hpl
        have hmul : (pl.num : ℝ) * 5 ≤ (j : ℝ) * (pl.den : ℝ) :=
          (div_le_div_iff₀ hd (by norm_num)).mp (by simpa [URat.toReal] using h1)
        exact_mod_cast hmul
      have hm2 : j * pu.den ≤ pu.num * 5 := by
        have hd := pu.den_pos_of_valid hpu
        have hmul : (j : ℝ) * (pu.den : ℝ) ≤ (pu.num : ℝ) * 5 :=
          (div_le_div_iff₀ (by norm_num) hd).mp (by simpa [URat.toReal] using h2)
        exact_mod_cast hmul
      exact ⟨Nat.ble_eq_true_of_le hm1, Nat.ble_eq_true_of_le hm2⟩
    split_ifs at hmode with hm_in
    · exact False.elim (hnot_in hm_in)
    · exact hmode.trans hmax0

theorem binom5CumHiAux_sound {plI : DInterval} {pl p : ℝ}
    (hplI : plI.mem pl) (hpl0 : 0 ≤ pl) (hp1 : p ≤ 1) (hp : pl ≤ p) (cnt : Nat) :
    (∑ r ∈ Finset.range cnt, signBinomWeight 5 p r) ≤ (binom5CumHiAux plI cnt).toReal := by
  have hsum_pl : (∑ r ∈ Finset.range cnt, signBinomWeight 5 pl r) ≤ (binom5CumHiAux plI cnt).toReal := by
    induction cnt with
    | zero => simp [binom5CumHiAux, SInt.toReal_zero]
    | succ r ih =>
      rw [Finset.sum_range_succ, binom5CumHiAux, SInt.toReal_add]
      exact add_le_add ih (mem_binom5TermDI hplI r).2
  rcases cnt with _ | k
  · simp [binom5CumHiAux, SInt.toReal_zero]
  · have hanti := signBinomCDF_antitoneOn 5 k ⟨hpl0, hp.trans hp1⟩ ⟨hpl0.trans hp, hp1⟩ hp
    exact hanti.trans hsum_pl

theorem mem_binom5CdfMidAux {pmI : DInterval} {pm : ℝ} (hpm : pmI.mem pm) (cnt : Nat) :
    (binom5CdfMidAux pmI cnt).mem (∑ r ∈ Finset.range cnt, signBinomWeight 5 pm r) := by
  induction cnt with
  | zero => simpa [binom5CdfMidAux] using DInterval.mem_zero
  | succ r ih =>
    rw [Finset.sum_range_succ, binom5CdfMidAux]
    exact DInterval.mem_add ih (mem_binom5TermDI hpm r)

private theorem inwardPolyLoPt_le (aS bS : SInt) :
    (inwardPolyLoPt aS bS).toReal ≤ inwardConcaveF aS.toReal bS.toReal := by
  unfold inwardPolyLoPt inwardConcaveF
  have ha := pt_mem aS
  have hb := pt_mem bS
  have hm := DInterval.mem_sub
    (DInterval.mem_sub (DInterval.mem_sub (DInterval.mem_add ha hb) (DInterval.mem_sq ha))
      (DInterval.mem_sq hb))
    (DInterval.mem_mul ha hb)
  linarith [hm.1]

private theorem inwardMinCandsLo_le {cands : List (SInt × SInt)} {out : SInt}
    (h : inwardMinCandsLo cands = some out) {p : SInt × SInt} (hp : p ∈ cands) :
    out.toReal ≤ inwardConcaveF p.1.toReal p.2.toReal := by
  induction cands generalizing out with
  | nil => simp at hp
  | cons q rest ih =>
    rcases q with ⟨qa, qb⟩
    unfold inwardMinCandsLo at h
    rcases List.mem_cons.mp hp with rfl | hrest
    · cases hm : inwardMinCandsLo rest with
      | none => rw [hm] at h; injection h with h'; subst h'; exact inwardPolyLoPt_le qa qb
      | some m =>
        rw [hm] at h; injection h with h'; subst h'
        rw [SInt.toReal_min]
        exact (min_le_left _ _).trans (inwardPolyLoPt_le qa qb)
    · cases hm : inwardMinCandsLo rest with
      | none =>
        cases rest with
        | nil => simp at hrest
        | cons hd tl =>
          rcases hd with ⟨ha, hb⟩
          unfold inwardMinCandsLo at hm
          cases htl : inwardMinCandsLo tl <;> rw [htl] at hm <;> simp at hm
      | some m =>
        rw [hm] at h; injection h with h'; subst h'
        rw [SInt.toReal_min]
        exact (min_le_right _ _).trans (ih hm hrest)

private theorem concave_quad_ge_min_endpoints (A B : ℝ) {L R x : ℝ} (hx : x ∈ Icc L R) :
    min (A + B * L - L ^ 2) (A + B * R - R ^ 2) ≤ A + B * x - x ^ 2 := by
  rcases eq_or_lt_of_le (hx.1.trans hx.2) with heq | hlt
  · have hxeq : x = L := by linarith [hx.1, hx.2]
    rw [hxeq]; exact min_le_left _ _
  · have hw : 0 < R - L := sub_pos.mpr hlt
    set t := (x - L) / (R - L)
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hx.1) hw.le
    have ht1 : 0 ≤ 1 - t := by
      have : 1 - t = (R - x) / (R - L) := by dsimp [t]; field_simp [hw.ne']; ring
      rw [this]; exact div_nonneg (sub_nonneg.mpr hx.2) hw.le
    have hx_eq : L + t * (R - L) = x := by dsimp [t]; field_simp [hw.ne']; ring
    have hid : (A + B * x - x ^ 2) -
        ((1 - t) * (A + B * L - L ^ 2) + t * (A + B * R - R ^ 2)) =
        t * (1 - t) * (R - L) ^ 2 := by
      rw [← hx_eq]; ring
    have hnn : 0 ≤ t * (1 - t) * (R - L) ^ 2 := by positivity
    set m := min (A + B * L - L ^ 2) (A + B * R - R ^ 2)
    have hm1 : (1 - t) * m ≤ (1 - t) * (A + B * L - L ^ 2) :=
      mul_le_mul_of_nonneg_left (min_le_left _ _) ht1
    have hm2 : t * m ≤ t * (A + B * R - R ^ 2) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) ht0
    linarith

theorem inwardMinDI_sound {l0 u0 l1 u1 d out : SInt} {a0 a1 : ℝ}
    (h : inwardMinDI l0 u0 l1 u1 d = some out)
    (ha0 : a0 ∈ Icc l0.toReal u0.toReal)
    (ha1 : a1 ∈ Icc l1.toReal u1.toReal)
    (hsum : a0 + a1 ≤ d.toReal) :
    0 ≤ out.toReal ∧ out.toReal ≤ inwardConcaveF a0 a1 := by
  unfold inwardMinDI at h
  set oneS := (DInterval.ofNat 1).lo
  have honeS : oneS.toReal = 1 := by dsimp [oneS]; rw [DInterval.toReal_ofNat_lo, Nat.cast_one]
  by_cases hg : (SInt.ble SInt.zero l0 && SInt.ble l0 u0 &&
      SInt.ble SInt.zero l1 && SInt.ble l1 u1 &&
      SInt.ble (SInt.add l0 l1) d && SInt.blt d oneS) = true
  · simp only [hg, ite_true] at h
    simp only [Bool.and_eq_true] at hg
    rcases hg with ⟨⟨⟨⟨⟨hl0_b, _⟩, hl1_b⟩, _⟩, hsum_lo_b⟩, hd1_b⟩
    have hl0 : 0 ≤ l0.toReal := by
      have hb := (SInt.ble_iff_toReal_le SInt.zero l0).mp hl0_b; rwa [SInt.toReal_zero] at hb
    have hl1 : 0 ≤ l1.toReal := by
      have hb := (SInt.ble_iff_toReal_le SInt.zero l1).mp hl1_b; rwa [SInt.toReal_zero] at hb
    have hd1 : d.toReal < 1 := by
      have hb := (SInt.blt_iff_toReal_lt d oneS).mp hd1_b; rwa [honeS] at hb
    have hF_nn : 0 ≤ inwardConcaveF a0 a1 :=
      inwardConcaveF_nonneg (hl0.trans ha0.1) (hl1.trans ha1.1) (hsum.trans hd1.le)
    by_cases hshort : SInt.ble (SInt.add d (SInt.add l0 l1)) oneS = true
    · simp only [hshort, ite_true, Option.some.injEq] at h
      subst h
      rw [SInt.toReal_maxZero]
      refine ⟨le_max_left 0 _, max_le hF_nn ?_⟩
      have hd_short : d.toReal + (l0.toReal + l1.toReal) ≤ 1 := by
        have hb := (SInt.ble_iff_toReal_le _ _).mp hshort
        rwa [SInt.toReal_add, SInt.toReal_add, honeS] at hb
      have hid : inwardConcaveF a0 a1 - inwardConcaveF l0.toReal l1.toReal =
          (a0 - l0.toReal) * (1 - a0 - a1 - l0.toReal) +
            (a1 - l1.toReal) * (1 - a1 - l0.toReal - l1.toReal) := by
        unfold inwardConcaveF; ring
      have hp1 : 0 ≤ (a0 - l0.toReal) * (1 - a0 - a1 - l0.toReal) :=
        mul_nonneg (by linarith [ha0.1]) (by linarith [hsum, hd_short, hl1])
      have hp2 : 0 ≤ (a1 - l1.toReal) * (1 - a1 - l0.toReal - l1.toReal) :=
        mul_nonneg (by linarith [ha1.1]) (by linarith [ha0.1, hsum, hd_short, hl0])
      linarith [inwardPolyLoPt_le l0 l1, hid, hp1, hp2]
    · simp only [hshort, Bool.false_eq_true, ite_false] at h
      set c0 := if SInt.ble (SInt.add l0 l1) d then [(l0, l1)] else []
      set c1 := if SInt.ble (SInt.add l0 u1) d then (l0, u1) :: c0 else c0
      set c2 := if SInt.ble (SInt.add u0 l1) d then (u0, l1) :: c1 else c1
      set c3 := if SInt.ble (SInt.add u0 u1) d then (u0, u1) :: c2 else c2
      set bAtL0 := SInt.sub d l0
      set c4 := if SInt.ble l1 bAtL0 && SInt.ble bAtL0 u1 then (l0, bAtL0) :: c3 else c3
      set bAtU0 := SInt.sub d u0
      set c5 := if SInt.ble l1 bAtU0 && SInt.ble bAtU0 u1 then (u0, bAtU0) :: c4 else c4
      set aAtL1 := SInt.sub d l1
      set c6 := if SInt.ble l0 aAtL1 && SInt.ble aAtL1 u0 then (aAtL1, l1) :: c5 else c5
      set aAtU1 := SInt.sub d u1
      set c7 := if SInt.ble l0 aAtU1 && SInt.ble aAtU1 u0 then (aAtU1, u1) :: c6 else c6
      have hc01 : ∀ x ∈ c0, x ∈ c1 := fun x hx => by dsimp [c1]; split_ifs <;> simp [hx]
      have hc12 : ∀ x ∈ c1, x ∈ c2 := fun x hx => by dsimp [c2]; split_ifs <;> simp [hx]
      have hc23 : ∀ x ∈ c2, x ∈ c3 := fun x hx => by dsimp [c3]; split_ifs <;> simp [hx]
      have hc34 : ∀ x ∈ c3, x ∈ c4 := fun x hx => by dsimp [c4]; split_ifs <;> simp [hx]
      have hc45 : ∀ x ∈ c4, x ∈ c5 := fun x hx => by dsimp [c5]; split_ifs <;> simp [hx]
      have hc56 : ∀ x ∈ c5, x ∈ c6 := fun x hx => by dsimp [c6]; split_ifs <;> simp [hx]
      have hc67 : ∀ x ∈ c6, x ∈ c7 := fun x hx => by dsimp [c7]; split_ifs <;> simp [hx]
      cases hm : inwardMinCandsLo c7 with
      | none => rw [hm] at h; simp at h
      | some m =>
        rw [hm] at h; injection h with h'; subst h'
        rw [SInt.toReal_maxZero]
        refine ⟨le_max_left 0 _, max_le hF_nn ?_⟩
        suffices hex : ∃ p ∈ c7, inwardConcaveF p.1.toReal p.2.toReal ≤ inwardConcaveF a0 a1 by
          obtain ⟨p, hp_mem, hp_le⟩ := hex
          exact (inwardMinCandsLo_le hm hp_mem).trans hp_le
        have hb_mem : a1 ∈ Icc l1.toReal (min u1.toReal (d.toReal - a0)) :=
          ⟨ha1.1, le_min ha1.2 (by linarith [hsum])⟩
        have hb_q := concave_quad_ge_min_endpoints (a0 - a0 ^ 2) (1 - a0) hb_mem
        have hF_rw : ∀ x y : ℝ, (x - x ^ 2) + (1 - x) * y - y ^ 2 = inwardConcaveF x y := by
          intros; unfold inwardConcaveF; ring
        rw [hF_rw, hF_rw, hF_rw] at hb_q
        rcases min_cases (inwardConcaveF a0 l1.toReal)
            (inwardConcaveF a0 (min u1.toReal (d.toReal - a0))) with ⟨hmin_eq, _⟩ | ⟨hmin_eq, _⟩
        · rw [hmin_eq] at hb_q
          have ha_mem : a0 ∈ Icc l0.toReal (min u0.toReal (d.toReal - l1.toReal)) :=
            ⟨ha0.1, le_min ha0.2 (by linarith [ha1.1, hsum])⟩
          have ha_q := concave_quad_ge_min_endpoints (l1.toReal - l1.toReal ^ 2) (1 - l1.toReal) ha_mem
          have hF_sym : ∀ x y : ℝ, (y - y ^ 2) + (1 - y) * x - x ^ 2 = inwardConcaveF x y := by
            intros; unfold inwardConcaveF; ring
          rw [hF_sym, hF_sym, hF_sym] at ha_q
          rcases min_cases (inwardConcaveF l0.toReal l1.toReal)
              (inwardConcaveF (min u0.toReal (d.toReal - l1.toReal)) l1.toReal) with ⟨hm2, _⟩ | ⟨hm2, _⟩
          · rw [hm2] at ha_q
            refine ⟨(l0, l1), hc67 _ (hc56 _ (hc45 _ (hc34 _ (hc23 _ (hc12 _ (hc01 _ ?_)))))),
              by linarith [hb_q, ha_q]⟩
            dsimp [c0]; simp [hsum_lo_b]
          · rw [hm2] at ha_q
            by_cases hu0_le : u0.toReal ≤ d.toReal - l1.toReal
            · rw [min_eq_left hu0_le] at ha_q
              have hb_u0 : SInt.ble (SInt.add u0 l1) d = true :=
                (SInt.ble_iff_toReal_le _ _).mpr (by rw [SInt.toReal_add]; linarith)
              refine ⟨(u0, l1), hc67 _ (hc56 _ (hc45 _ (hc34 _ (hc23 _ ?_)))),
                by linarith [hb_q, ha_q]⟩
              dsimp [c2]; simp [hb_u0]
            · rw [min_eq_right (le_of_not_ge hu0_le)] at ha_q
              have haAt : aAtL1.toReal = d.toReal - l1.toReal := SInt.toReal_sub d l1
              have hb_aAt : (SInt.ble l0 aAtL1 && SInt.ble aAtL1 u0) = true := by
                rw [Bool.and_eq_true, SInt.ble_iff_toReal_le, SInt.ble_iff_toReal_le, haAt]
                exact ⟨by linarith [ha0.1, ha1.1, hsum], by linarith⟩
              refine ⟨(aAtL1, l1), hc67 _ ?_, by dsimp; rw [haAt]; linarith [hb_q, ha_q]⟩
              dsimp [c6]; simp [hb_aAt]
        · rw [hmin_eq] at hb_q
          by_cases ha_u1 : a0 ≤ d.toReal - u1.toReal
          · rw [min_eq_left (by linarith : u1.toReal ≤ d.toReal - a0)] at hb_q
            have ha_mem : a0 ∈ Icc l0.toReal (min u0.toReal (d.toReal - u1.toReal)) :=
              ⟨ha0.1, le_min ha0.2 ha_u1⟩
            have ha_q := concave_quad_ge_min_endpoints (u1.toReal - u1.toReal ^ 2) (1 - u1.toReal) ha_mem
            have hF_sym : ∀ x y : ℝ, (y - y ^ 2) + (1 - y) * x - x ^ 2 = inwardConcaveF x y := by
              intros; unfold inwardConcaveF; ring
            rw [hF_sym, hF_sym, hF_sym] at ha_q
            rcases min_cases (inwardConcaveF l0.toReal u1.toReal)
                (inwardConcaveF (min u0.toReal (d.toReal - u1.toReal)) u1.toReal) with ⟨hm2, _⟩ | ⟨hm2, _⟩
            · rw [hm2] at ha_q
              have hb_l0u1 : SInt.ble (SInt.add l0 u1) d = true :=
                (SInt.ble_iff_toReal_le _ _).mpr (by rw [SInt.toReal_add]; linarith [ha0.1, ha_u1])
              refine ⟨(l0, u1), hc67 _ (hc56 _ (hc45 _ (hc34 _ (hc23 _ (hc12 _ ?_))))),
                by linarith [hb_q, ha_q]⟩
              dsimp [c1]; simp [hb_l0u1]
            · rw [hm2] at ha_q
              by_cases hu0_u1 : u0.toReal ≤ d.toReal - u1.toReal
              · rw [min_eq_left hu0_u1] at ha_q
                have hb_u0u1 : SInt.ble (SInt.add u0 u1) d = true :=
                  (SInt.ble_iff_toReal_le _ _).mpr (by rw [SInt.toReal_add]; linarith)
                refine ⟨(u0, u1), hc67 _ (hc56 _ (hc45 _ (hc34 _ ?_))), by linarith [hb_q, ha_q]⟩
                dsimp [c3]; simp [hb_u0u1]
              · rw [min_eq_right (le_of_not_ge hu0_u1)] at ha_q
                have haAt : aAtU1.toReal = d.toReal - u1.toReal := SInt.toReal_sub d u1
                have hb_aAt : (SInt.ble l0 aAtU1 && SInt.ble aAtU1 u0) = true := by
                  rw [Bool.and_eq_true, SInt.ble_iff_toReal_le, SInt.ble_iff_toReal_le, haAt]
                  exact ⟨by linarith [ha0.1, ha_u1], by linarith⟩
                refine ⟨(aAtU1, u1), ?_, by dsimp; rw [haAt]; linarith [hb_q, ha_q]⟩
                dsimp [c7]; simp [hb_aAt]
          · have hd_le_u1 : d.toReal - a0 ≤ u1.toReal := by linarith
            rw [min_eq_right hd_le_u1] at hb_q
            set L := max l0.toReal (d.toReal - u1.toReal)
            set R := min u0.toReal (d.toReal - l1.toReal)
            have ha_mem : a0 ∈ Icc L R :=
              ⟨max_le ha0.1 (by linarith), le_min ha0.2 (by linarith [ha1.1, hsum])⟩
            have ha_q := concave_quad_ge_min_endpoints (d.toReal - d.toReal ^ 2) d.toReal ha_mem
            have hF_diag : ∀ x : ℝ, (d.toReal - d.toReal ^ 2) + d.toReal * x - x ^ 2 =
                inwardConcaveF x (d.toReal - x) := by intros; unfold inwardConcaveF; ring
            rw [hF_diag, hF_diag, hF_diag] at ha_q
            rcases min_cases (inwardConcaveF L (d.toReal - L))
                (inwardConcaveF R (d.toReal - R)) with ⟨hm2, _⟩ | ⟨hm2, _⟩
            · rw [hm2] at ha_q
              by_cases hl0_ge : d.toReal - u1.toReal ≤ l0.toReal
              · have hL_eq : L = l0.toReal := max_eq_left hl0_ge
                rw [hL_eq] at ha_q
                have hbAt : bAtL0.toReal = d.toReal - l0.toReal := SInt.toReal_sub d l0
                have hb_c4 : (SInt.ble l1 bAtL0 && SInt.ble bAtL0 u1) = true := by
                  rw [Bool.and_eq_true, SInt.ble_iff_toReal_le, SInt.ble_iff_toReal_le, hbAt]
                  exact ⟨by linarith [ha0.1, ha1.1, hsum], by linarith⟩
                refine ⟨(l0, bAtL0), hc67 _ (hc56 _ (hc45 _ ?_)),
                  by dsimp; rw [hbAt]; linarith [hb_q, ha_q]⟩
                dsimp [c4]; simp [hb_c4]
              · have hL_eq : L = d.toReal - u1.toReal := max_eq_right (le_of_not_ge hl0_ge)
                rw [hL_eq, show d.toReal - (d.toReal - u1.toReal) = u1.toReal by ring] at ha_q
                have haAt : aAtU1.toReal = d.toReal - u1.toReal := SInt.toReal_sub d u1
                have hb_c7 : (SInt.ble l0 aAtU1 && SInt.ble aAtU1 u0) = true := by
                  rw [Bool.and_eq_true, SInt.ble_iff_toReal_le, SInt.ble_iff_toReal_le, haAt]
                  exact ⟨by linarith, by linarith [ha0.2, hd_le_u1]⟩
                refine ⟨(aAtU1, u1), ?_, by dsimp; rw [haAt]; linarith [hb_q, ha_q]⟩
                dsimp [c7]; simp [hb_c7]
            · rw [hm2] at ha_q
              by_cases hu0_le : u0.toReal ≤ d.toReal - l1.toReal
              · have hR_eq : R = u0.toReal := min_eq_left hu0_le
                rw [hR_eq] at ha_q
                have hbAt : bAtU0.toReal = d.toReal - u0.toReal := SInt.toReal_sub d u0
                have hb_c5 : (SInt.ble l1 bAtU0 && SInt.ble bAtU0 u1) = true := by
                  rw [Bool.and_eq_true, SInt.ble_iff_toReal_le, SInt.ble_iff_toReal_le, hbAt]
                  exact ⟨by linarith, by linarith [ha0.2, hd_le_u1]⟩
                refine ⟨(u0, bAtU0), hc67 _ (hc56 _ ?_),
                  by dsimp; rw [hbAt]; linarith [hb_q, ha_q]⟩
                dsimp [c5]; simp [hb_c5]
              · have hR_eq : R = d.toReal - l1.toReal := min_eq_right (le_of_not_ge hu0_le)
                rw [hR_eq, show d.toReal - (d.toReal - l1.toReal) = l1.toReal by ring] at ha_q
                have haAt : aAtL1.toReal = d.toReal - l1.toReal := SInt.toReal_sub d l1
                have hb_c6 : (SInt.ble l0 aAtL1 && SInt.ble aAtL1 u0) = true := by
                  rw [Bool.and_eq_true, SInt.ble_iff_toReal_le, SInt.ble_iff_toReal_le, haAt]
                  exact ⟨by linarith [ha0.1, ha1.1, hsum], by linarith⟩
                refine ⟨(aAtL1, l1), hc67 _ ?_, by dsimp; rw [haAt]; linarith [hb_q, ha_q]⟩
                dsimp [c6]; simp [hb_c6]
  · simp [hg] at h

private theorem inwardMinDI_bounds_nonneg {l0 u0 l1 u1 d out : SInt}
    (h : inwardMinDI l0 u0 l1 u1 d = some out) :
    0 ≤ l0.toReal ∧ 0 ≤ l1.toReal := by
  unfold inwardMinDI at h
  by_cases hg : (SInt.ble SInt.zero l0 && SInt.ble l0 u0 &&
      SInt.ble SInt.zero l1 && SInt.ble l1 u1 &&
      SInt.ble (SInt.add l0 l1) d && SInt.blt d (DInterval.ofNat 1).lo) = true
  · simp only [Bool.and_eq_true] at hg
    rcases hg with ⟨⟨⟨⟨⟨hl0, _⟩, hl1⟩, _⟩, _⟩, _⟩
    have h0 := (SInt.ble_iff_toReal_le SInt.zero l0).mp hl0
    have h1 := (SInt.ble_iff_toReal_le SInt.zero l1).mp hl1
    rw [SInt.toReal_zero] at h0 h1
    exact ⟨h0, h1⟩
  · simp [hg] at h

/-! ## 3. `boxSharpLowerDI`, `applySharpCutsDI`, `quadraticCapPanel039DI`, Cubics, and `concave4DI` -/

private theorem boxSharpLower_side_term_le
    {wLo w sLo s cLo cReal a u rv cSq : ℝ}
    (hw0 : 0 ≤ w) (hw : wLo ≤ w)
    (hs0 : 0 ≤ sLo) (hs : sLo ≤ s)
    (hc0 : 0 ≤ cLo) (hc : cLo ≤ cReal)
    (_hu : a ≤ u)
    (hcsq0 : 0 ≤ cSq)
    (hrv0 : 0 ≤ rv) (hrv : rv ≤ s ^ 2 / a) :
    wLo * (sLo * cLo + cSq * rv) ≤ w * (cReal * s + cSq * s ^ 2 / a) := by
  have hi1 : sLo * cLo ≤ cReal * s := by
    have := mul_le_mul hc hs hs0 (hc0.trans hc)
    linarith
  have hi2 : cSq * rv ≤ cSq * s ^ 2 / a := by
    have := mul_le_mul_of_nonneg_left hrv hcsq0
    linarith [show cSq * (s ^ 2 / a) = cSq * s ^ 2 / a by ring]
  exact mul_le_mul hw (add_le_add hi1 hi2)
    (add_nonneg (mul_nonneg hs0 hc0) (mul_nonneg hcsq0 hrv0)) hw0

theorem boxSharpLowerDI_sound
    {plI puI vlI vhI sI s0I s1I : DInterval} {l0 u0 l1 u1 d out : SInt}
    {p s s0 s1 hScale dDef a0 a1 : ℝ}
    (h : boxSharpLowerDI plI puI vlI vhI sI s0I s1I l0 u0 l1 u1 d = some out)
    (hpI : p ∈ Icc plI.lo.toReal puI.hi.toReal)
    (hpu_lt1 : puI.hi.toReal ≤ 1)
    (hvl : vlI.lo.toReal ≤ p * (1 - p)) (hvh : p * (1 - p) ≤ vhI.hi.toReal)
    (hs : s ≤ sI.hi.toReal) (hs0_nn : 0 ≤ s0I.lo.toReal) (hs0 : s0I.lo.toReal ≤ s0)
    (hs1_nn : 0 ≤ s1I.lo.toReal) (hs1 : s1I.lo.toReal ≤ s1)
    (ha0_z : a0 = 0 → s0 = 0) (ha1_z : a1 = 0 → s1 = 0)
    (hh_pos : 0 < hScale) (hh2 : hScale ^ 2 = p * (1 - p) + s)
    (hdDef_nn : 0 ≤ dDef)
    (ha0 : a0 ∈ Icc l0.toReal u0.toReal) (ha1 : a1 ∈ Icc l1.toReal u1.toReal)
    (hsum : a0 + a1 ≤ d.toReal)
    (hsharp : ∀ {σ : ℝ}, 1 ≤ σ → σ ≤ Real.sqrt 10 →
      bernoulliDefectSq σ p + 6 * (p * (1 - p)) * inwardConcaveF a0 a1 +
        (1 - p) * ((3 * p * (σ + 3) - (σ + 7) * a0) * s0 + (σ + 1) * s0 ^ 2 / a0) +
        p * ((3 * (1 - p) * (σ + 1) - (σ + 5) * a1) * s1 + (σ - 1) * s1 ^ 2 / a1) ≤
      dDef * hScale ^ 3) :
    out.toReal ≤ dDef := by
  unfold boxSharpLowerDI at h
  cases hfm : inwardMinDI l0 u0 l1 u1 d with
  | none => rw [hfm] at h; simp at h
  | some fMin =>
    rw [hfm] at h; dsimp only at h
    obtain ⟨hl0_nn, hl1_nn⟩ := inwardMinDI_bounds_nonneg hfm
    have ha0_nn : 0 ≤ a0 := hl0_nn.trans ha0.1
    have ha1_nn : 0 ≤ a1 := hl1_nn.trans ha1.1
    obtain ⟨hfMin_nn, hfMin_le⟩ := inwardMinDI_sound hfm ha0 ha1 hsum
    set one := DInterval.ofNat 1
    set ss : DInterval := ⟨sigma10DI.lo, sigma10DI.lo⟩
    set qLo := DInterval.sub one ⟨puI.hi, puI.hi⟩
    set plLo : DInterval := ⟨plI.lo, plI.lo⟩
    set u0Pt : DInterval := ⟨u0, u0⟩
    set u1Pt : DInterval := ⟨u1, u1⟩
    set c0 := DInterval.sub
      (DInterval.mul (DInterval.mulNat 3 plLo) (DInterval.add ss (DInterval.ofNat 3)))
      (DInterval.mul (DInterval.add ss (DInterval.ofNat 7)) u0Pt)
    set c1 := DInterval.sub
      (DInterval.mul (DInterval.mulNat 3 qLo) (DInterval.add ss one))
      (DInterval.mul (DInterval.add ss (DInterval.ofNat 5)) u1Pt)
    by_cases hcond : (SInt.ble SInt.zero c0.lo && SInt.ble SInt.zero c1.lo &&
        SInt.ble u0 (DInterval.mulNat 3 plLo).lo &&
        SInt.ble u1 (DInterval.mulNat 3 qLo).lo &&
        (u0Pt.posGuard || Nat.beq s0I.lo.mag 0) &&
        (u1Pt.posGuard || Nat.beq s1I.lo.mag 0)) = true
    · simp only [hcond, ↓reduceIte] at h
      set h2Hi := DInterval.add ⟨vhI.hi, vhI.hi⟩ ⟨sI.hi, sI.hi⟩
      cases hh3 : DInterval.sqrtChecked (DInterval.pow h2Hi 3) with
      | none => rw [hh3] at h; simp at h
      | some h3Hi =>
        rw [hh3] at h; dsimp only at h
        set h3Pt : DInterval := ⟨h3Hi.hi, h3Hi.hi⟩
        cases hh3p : h3Pt.posGuard with
        | false => rw [hh3p] at h; simp at h
        | true =>
          rw [hh3p] at h; simp only [↓reduceIte, Option.some.injEq] at h
          set σ := sigma10DI.lo.toReal
          set coBin : Coeffs5DI :=
            ⟨DInterval.zero, DInterval.sub ss one,
             DInterval.sub (DInterval.neg (DInterval.mulNat 3 ss)) (DInterval.ofNat 3),
             DInterval.add (DInterval.mulNat 4 ss) (DInterval.ofNat 10),
             DInterval.sub (DInterval.neg (DInterval.mulNat 2 ss)) (DInterval.ofNat 6)⟩
          set binLo := (bernstein4BoundsDI coBin plLo ⟨puI.hi, puI.hi⟩).1
          set s0l : DInterval := ⟨s0I.lo, s0I.lo⟩
          set s1l : DInterval := ⟨s1I.lo, s1I.lo⟩
          set r0 := if u0Pt.posGuard then DInterval.divPos (DInterval.sq s0l) u0Pt else DInterval.zero
          set r1 := if u1Pt.posGuard then DInterval.divPos (DInterval.sq s1l) u1Pt else DInterval.zero
          set raw := DInterval.add
            (DInterval.add
              (DInterval.add ⟨binLo, binLo⟩
                (DInterval.mul (DInterval.mulNat 6 ⟨vlI.lo, vlI.lo⟩) ⟨fMin, fMin⟩))
              (DInterval.mul plLo
                (DInterval.add (DInterval.mul s1l c1) (DInterval.mul (DInterval.sub ss one) r1))))
            (DInterval.mul qLo
              (DInterval.add (DInterval.mul s0l c0) (DInterval.mul (DInterval.add ss one) r0)))
          have hout_eq : (DInterval.divPos ⟨SInt.maxZero raw.lo, SInt.maxZero raw.lo⟩ h3Pt).lo = out := h
          clear h
          have hσ1 : 1 ≤ σ := sigma10DI_lo_gt_one.le
          have hσ10 : σ ≤ Real.sqrt 10 := mem_sigma10DI.1
          have hsh := hsharp hσ1 hσ10
          have hss_m : ss.mem σ := ⟨le_rfl, le_rfl⟩
          have hqLo_m : qLo.mem (1 - puI.hi.toReal) := by
            simpa using DInterval.mem_sub (DInterval.mem_ofNat 1) (pt_mem puI.hi)
          have hc0_m : c0.mem (3 * plI.lo.toReal * (σ + 3) - (σ + 7) * u0.toReal) := by
            have hm := DInterval.mem_sub
              (DInterval.mem_mul (DInterval.mem_mulNat 3 (pt_mem plI.lo))
                (DInterval.mem_add hss_m (DInterval.mem_ofNat 3)))
              (DInterval.mem_mul (DInterval.mem_add hss_m (DInterval.mem_ofNat 7)) (pt_mem u0))
            push_cast at hm; exact hm
          have hc1_m : c1.mem (3 * (1 - puI.hi.toReal) * (σ + 1) - (σ + 5) * u1.toReal) := by
            have hm := DInterval.mem_sub
              (DInterval.mem_mul (DInterval.mem_mulNat 3 hqLo_m)
                (DInterval.mem_add hss_m (DInterval.mem_ofNat 1)))
              (DInterval.mem_mul (DInterval.mem_add hss_m (DInterval.mem_ofNat 5)) (pt_mem u1))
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
              hco1 hco2 hco3 hco4 (pt_mem plI.lo) (pt_mem puI.hi)
            refine (hbin_min p hpI).trans_eq ?_
            unfold bernoulliDefectSq; ring
          clear_value binLo coBin
          simp only [Bool.and_eq_true] at hcond
          rcases hcond with ⟨⟨⟨⟨⟨hc0_b, hc1_b⟩, hu0_b⟩, _⟩, _⟩, _⟩
          have hr0_m : ∃ r0v : ℝ, r0.mem r0v ∧ 0 ≤ r0v ∧ r0v ≤ s0 ^ 2 / a0 := by
            dsimp [r0]
            split_ifs with hu0p
            · have hu0_pos : 0 < u0.toReal := (DInterval.posGuard_iff u0Pt).mp hu0p
              refine ⟨s0I.lo.toReal ^ 2 / u0.toReal,
                DInterval.mem_divPos hu0p (DInterval.mem_sq (pt_mem s0I.lo)) (pt_mem u0),
                by positivity, ?_⟩
              rcases eq_or_lt_of_le ha0_nn with rfl | ha0_pos
              · have hs00 := ha0_z rfl
                have hl00 : s0I.lo.toReal = 0 := le_antisymm (hs0.trans_eq hs00) hs0_nn
                simp [hl00, hs00]
              · exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ hs0_nn hs0 2) hu0_pos.le).trans
                  (div_le_div_of_nonneg_left (sq_nonneg s0) ha0_pos ha0.2)
            · exact ⟨0, DInterval.mem_zero, le_rfl, div_nonneg (sq_nonneg s0) ha0_nn⟩
          have hr1_m : ∃ r1v : ℝ, r1.mem r1v ∧ 0 ≤ r1v ∧ r1v ≤ s1 ^ 2 / a1 := by
            dsimp [r1]
            split_ifs with hu1p
            · have hu1_pos : 0 < u1.toReal := (DInterval.posGuard_iff u1Pt).mp hu1p
              refine ⟨s1I.lo.toReal ^ 2 / u1.toReal,
                DInterval.mem_divPos hu1p (DInterval.mem_sq (pt_mem s1I.lo)) (pt_mem u1),
                by positivity, ?_⟩
              rcases eq_or_lt_of_le ha1_nn with rfl | ha1_pos
              · have hs10 := ha1_z rfl
                have hl10 : s1I.lo.toReal = 0 := le_antisymm (hs1.trans_eq hs10) hs1_nn
                simp [hl10, hs10]
              · exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ hs1_nn hs1 2) hu1_pos.le).trans
                  (div_le_div_of_nonneg_left (sq_nonneg s1) ha1_pos ha1.2)
            · exact ⟨0, DInterval.mem_zero, le_rfl, div_nonneg (sq_nonneg s1) ha1_nn⟩
          obtain ⟨r0v, hr0_mem, hr0_nn, hr0_le⟩ := hr0_m
          obtain ⟨r1v, hr1_mem, hr1_nn, hr1_le⟩ := hr1_m
          have hraw_m : raw.mem ((binLo.toReal + 6 * vlI.lo.toReal * fMin.toReal +
              plI.lo.toReal * (s1I.lo.toReal * (3 * (1 - puI.hi.toReal) * (σ + 1) - (σ + 5) * u1.toReal) +
                (σ - 1) * r1v)) +
              (1 - puI.hi.toReal) * (s0I.lo.toReal * (3 * plI.lo.toReal * (σ + 3) - (σ + 7) * u0.toReal) +
                (σ + 1) * r0v)) := by
            have hm := DInterval.mem_add
              (DInterval.mem_add
                (DInterval.mem_add (pt_mem binLo)
                  (DInterval.mem_mul (DInterval.mem_mulNat 6 (pt_mem vlI.lo)) (pt_mem fMin)))
                (DInterval.mem_mul (pt_mem plI.lo)
                  (DInterval.mem_add (DInterval.mem_mul (pt_mem s1I.lo) hc1_m)
                    (DInterval.mem_mul (DInterval.mem_sub hss_m (DInterval.mem_ofNat 1)) hr1_mem))))
              (DInterval.mem_mul hqLo_m
                (DInterval.mem_add (DInterval.mem_mul (pt_mem s0I.lo) hc0_m)
                  (DInterval.mem_mul (DInterval.mem_add hss_m (DInterval.mem_ofNat 1)) hr0_mem)))
            push_cast at hm
            simpa only [mul_assoc] using hm
          have hplLo_mul3 := (DInterval.mem_mulNat 3 (pt_mem plI.lo)).1
          rw [Nat.cast_ofNat] at hplLo_mul3
          have hu0_le_3pl : u0.toReal ≤ (DInterval.mulNat 3 plLo).lo.toReal :=
            (SInt.ble_iff_toReal_le _ _).mp hu0_b
          have hu0_le_3pl_r : u0.toReal ≤ 3 * plI.lo.toReal := hu0_le_3pl.trans hplLo_mul3
          clear hu0_le_3pl hplLo_mul3 hu0_b
          clear_value raw r0 r1 s0l s1l c0 c1 u0Pt u1Pt plLo qLo ss one σ
          have hplLo_nn : 0 ≤ plI.lo.toReal := by linarith [ha0_nn, ha0.2, hu0_le_3pl_r]
          have hp_nn : 0 ≤ p := hplLo_nn.trans hpI.1
          have h1p_nn : 0 ≤ 1 - p := by linarith [hpI.2, hpu_lt1]
          have hc0_nn : 0 ≤ c0.lo.toReal := by
            have hb := (SInt.ble_iff_toReal_le SInt.zero c0.lo).mp hc0_b; rwa [SInt.toReal_zero] at hb
          have hc1_nn : 0 ≤ c1.lo.toReal := by
            have hb := (SInt.ble_iff_toReal_le SInt.zero c1.lo).mp hc1_b; rwa [SInt.toReal_zero] at hb
          have hinw_term : 6 * vlI.lo.toReal * fMin.toReal ≤
              6 * (p * (1 - p)) * inwardConcaveF a0 a1 := by
            rcases le_or_gt 0 vlI.lo.toReal with hv0 | hvneg
            · nlinarith [mul_le_mul hvl hfMin_le hfMin_nn (mul_nonneg hp_nn h1p_nn)]
            · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) hfMin_nn).trans
                (mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg hp_nn h1p_nn)) (hfMin_nn.trans hfMin_le))
          have ht1_le : plI.lo.toReal * (s1I.lo.toReal * (3 * (1 - puI.hi.toReal) * (σ + 1) - (σ + 5) * u1.toReal) +
                (σ - 1) * r1v) ≤
              p * ((3 * (1 - p) * (σ + 1) - (σ + 5) * a1) * s1 + (σ - 1) * s1 ^ 2 / a1) := by
            have hcoef : 3 * (1 - puI.hi.toReal) * (σ + 1) - (σ + 5) * u1.toReal ≤
                3 * (1 - p) * (σ + 1) - (σ + 5) * a1 := by
              have h1 : 1 - puI.hi.toReal ≤ 1 - p := sub_le_sub_left hpI.2 1
              have h2 : 0 ≤ σ + 1 := by linarith
              have h3 : 0 ≤ σ + 5 := by linarith
              linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 3)) h2,
                        mul_le_mul_of_nonneg_left ha1.2 h3]
            exact boxSharpLower_side_term_le hp_nn hpI.1 hs1_nn hs1
              (hc1_nn.trans hc1_m.1) hcoef ha1.2 (by linarith) hr1_nn hr1_le
          have ht0_le : (1 - puI.hi.toReal) * (s0I.lo.toReal * (3 * plI.lo.toReal * (σ + 3) - (σ + 7) * u0.toReal) +
                (σ + 1) * r0v) ≤
              (1 - p) * ((3 * p * (σ + 3) - (σ + 7) * a0) * s0 + (σ + 1) * s0 ^ 2 / a0) := by
            have hcoef : 3 * plI.lo.toReal * (σ + 3) - (σ + 7) * u0.toReal ≤
                3 * p * (σ + 3) - (σ + 7) * a0 := by
              have h2 : 0 ≤ σ + 3 := by linarith
              have h3 : 0 ≤ σ + 7 := by linarith
              linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpI.1 (by norm_num : (0 : ℝ) ≤ 3)) h2,
                        mul_le_mul_of_nonneg_left ha0.2 h3]
            exact boxSharpLower_side_term_le h1p_nn (sub_le_sub_left hpI.2 1) hs0_nn hs0
              (hc0_nn.trans hc0_m.1) hcoef ha0.2 (by linarith) hr0_nn hr0_le
          have hrawPos_le : (SInt.maxZero raw.lo).toReal ≤ dDef * hScale ^ 3 := by
            rw [SInt.toReal_maxZero]
            exact max_le (mul_nonneg hdDef_nn (pow_nonneg hh_pos.le 3))
              (hraw_m.1.trans (by linarith [hbin_le, hinw_term, ht0_le, ht1_le, hsh]))
          have hh2_le : hScale ^ 2 ≤ vhI.hi.toReal + sI.hi.toReal := by linarith [hh2, hvh, hs]
          have hh2_m : h2Hi.mem (vhI.hi.toReal + sI.hi.toReal) :=
            DInterval.mem_add (pt_mem vhI.hi) (pt_mem sI.hi)
          have hh3_m := DInterval.mem_sqrtChecked hh3 (DInterval.mem_pow hh2_m 3)
          have hh3_le : hScale ^ 3 ≤ h3Hi.hi.toReal := by
            have hsq_eq : Real.sqrt ((hScale ^ 2) ^ 3) = hScale ^ 3 := by
              have : (hScale ^ 2) ^ 3 = (hScale ^ 3) ^ 2 := by ring
              rw [this, Real.sqrt_sq (pow_nonneg hh_pos.le 3)]
            rw [← hsq_eq]
            exact (Real.sqrt_le_sqrt (pow_le_pow_left₀ (sq_nonneg hScale) hh2_le 3)).trans hh3_m.2
          have hdiv_m := DInterval.mem_divPos hh3p (pt_mem (SInt.maxZero raw.lo)) (pt_mem h3Hi.hi)
          have hh3Hi_pos : 0 < h3Hi.hi.toReal := (DInterval.posGuard_iff h3Pt).mp hh3p
          rw [← hout_eq]
          refine hdiv_m.1.trans ?_
          rw [div_le_iff₀ hh3Hi_pos]
          calc
            (SInt.maxZero raw.lo).toReal ≤ dDef * hScale ^ 3 := hrawPos_le
            _ ≤ dDef * h3Hi.hi.toReal := mul_le_mul_of_nonneg_left hh3_le hdDef_nn
    · simp [hcond] at h

theorem applySharpCutsDI_sound
    {plI puI vlI vhI sI s0I s1I : DInterval}
    {a0l l1 d dCap a0Cur a1Cur a0Out a1Out : SInt}
    {cuts : List (Bool × SInt)}
    {p s s0 s1 hScale dDef a0 a1 : ℝ}
    (h : applySharpCutsDI plI puI vlI vhI sI s0I s1I a0l l1 d dCap a0Cur a1Cur cuts = some (a0Out, a1Out))
    (hpI : p ∈ Icc plI.lo.toReal puI.hi.toReal) (hpu_lt1 : puI.hi.toReal ≤ 1)
    (hvl : vlI.lo.toReal ≤ p * (1 - p)) (hvh : p * (1 - p) ≤ vhI.hi.toReal)
    (hs : s ≤ sI.hi.toReal) (hs0_nn : 0 ≤ s0I.lo.toReal) (hs0 : s0I.lo.toReal ≤ s0)
    (hs1_nn : 0 ≤ s1I.lo.toReal) (hs1 : s1I.lo.toReal ≤ s1)
    (ha0_z : a0 = 0 → s0 = 0) (ha1_z : a1 = 0 → s1 = 0)
    (hh_pos : 0 < hScale) (hh2 : hScale ^ 2 = p * (1 - p) + s)
    (hdDef_nn : 0 ≤ dDef) (hdDef_le : dDef ≤ dCap.toReal)
    (ha0 : a0 ∈ Icc a0l.toReal a0Cur.toReal) (ha1 : a1 ∈ Icc l1.toReal a1Cur.toReal)
    (hsum : a0 + a1 ≤ d.toReal)
    (hsharp : ∀ {σ : ℝ}, 1 ≤ σ → σ ≤ Real.sqrt 10 →
      bernoulliDefectSq σ p + 6 * (p * (1 - p)) * inwardConcaveF a0 a1 +
        (1 - p) * ((3 * p * (σ + 3) - (σ + 7) * a0) * s0 + (σ + 1) * s0 ^ 2 / a0) +
        p * ((3 * (1 - p) * (σ + 1) - (σ + 5) * a1) * s1 + (σ - 1) * s1 ^ 2 / a1) ≤
      dDef * hScale ^ 3) :
    a0 ∈ Icc a0l.toReal a0Out.toReal ∧ a1 ∈ Icc l1.toReal a1Out.toReal := by
  induction cuts generalizing a0Cur a1Cur with
  | nil =>
    unfold applySharpCutsDI at h
    injection h with h'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj h'
    exact ⟨ha0, ha1⟩
  | cons hd rest ih =>
    rcases hd with ⟨isA1, mid⟩
    unfold applySharpCutsDI at h
    cases isA1
    · simp only [Bool.false_eq_true, ↓reduceIte] at h
      by_cases hord : (SInt.ble a0l mid && SInt.ble mid a0Cur) = true
      · simp only [hord, ↓reduceIte] at h
        cases hbsl : boxSharpLowerDI plI puI vlI vhI sI s0I s1I mid a0Cur l1 a1Cur d with
        | none => rw [hbsl] at h; simp at h
        | some vBsl =>
          rw [hbsl] at h; dsimp only at h
          cases hgt : SInt.blt dCap vBsl with
          | false => rw [hgt] at h; simp at h
          | true =>
            rw [hgt] at h; simp only [↓reduceIte] at h
            have ha0_mid : a0 ≤ mid.toReal := by
              by_contra hnot
              have hv_le := boxSharpLowerDI_sound hbsl hpI hpu_lt1 hvl hvh hs hs0_nn hs0
                hs1_nn hs1 ha0_z ha1_z hh_pos hh2 hdDef_nn ⟨le_of_not_ge hnot, ha0.2⟩ ha1 hsum hsharp
              have hv_gt := (SInt.blt_iff_toReal_lt dCap vBsl).mp hgt
              linarith
            exact ih h ⟨ha0.1, ha0_mid⟩ ha1
      · simp [hord] at h
    · simp only [↓reduceIte] at h
      by_cases hord : (SInt.ble l1 mid && SInt.ble mid a1Cur) = true
      · simp only [hord, ↓reduceIte] at h
        cases hbsl : boxSharpLowerDI plI puI vlI vhI sI s0I s1I a0l a0Cur mid a1Cur d with
        | none => rw [hbsl] at h; simp at h
        | some vBsl =>
          rw [hbsl] at h; dsimp only at h
          cases hgt : SInt.blt dCap vBsl with
          | false => rw [hgt] at h; simp at h
          | true =>
            rw [hgt] at h; simp only [↓reduceIte] at h
            have ha1_mid : a1 ≤ mid.toReal := by
              by_contra hnot
              have hv_le := boxSharpLowerDI_sound hbsl hpI hpu_lt1 hvl hvh hs hs0_nn hs0
                hs1_nn hs1 ha0_z ha1_z hh_pos hh2 hdDef_nn ha0 ⟨le_of_not_ge hnot, ha1.2⟩ hsum hsharp
              have hv_gt := (SInt.blt_iff_toReal_lt dCap vBsl).mp hgt
              linarith
            exact ih h ha0 ⟨ha1.1, ha1_mid⟩
      · simp [hord] at h

/-- Real evaluation of one `Panel039QuadSpec` at `H : ℝ`. -/
def panel039QuadVal (q : Panel039QuadSpec) (H : ℝ) : ℝ :=
  if 0 ≤ H then q.a.toReal + q.fPlus.toReal * H - q.qBudget.toReal * H ^ 2
  else q.a.toReal + q.fMinus.toReal * (-H) - q.qBudget.toReal * H ^ 2

def maxQuadSpecsReal (H : ℝ) : List Panel039QuadSpec → ℝ
  | [] => 0
  | [q] => panel039QuadVal q H
  | q :: rest => max (panel039QuadVal q H) (maxQuadSpecsReal H rest)

/-- Maximum over the 6 phase quadratics of `n5.count-002` (`panel039.json`). -/
def panel039QuadMax (H : ℝ) : ℝ :=
  maxQuadSpecsReal H panel039QuadSpecs

private theorem evalConcaveQuadHiDI_sound {aU fU qU : URat} {l h out : SInt} {x : ℝ}
    (ha : aU.valid = true) (hf : fU.valid = true) (hq : qU.pos = true)
    (hx : x ∈ Icc l.toReal h.toReal)
    (heval : evalConcaveQuadHiDI aU fU qU l h = some out) :
    aU.toReal + fU.toReal * x - qU.toReal * x ^ 2 ≤ out.toReal := by
  unfold evalConcaveQuadHiDI at heval
  dsimp only at heval
  have hq_pos : 0 < qU.toReal := qU.toReal_pos_of_pos hq
  have hq_v : qU.valid = true := URat.valid_of_pos hq
  have haI := DInterval.mem_ofURat ha
  have hfI := DInterval.mem_ofURat hf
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
      set vstar := fU.toReal / (2 * qU.toReal)
      have hcsq : ∀ y : ℝ, aU.toReal + fU.toReal * y - qU.toReal * y ^ 2 =
          (aU.toReal + fU.toReal ^ 2 / (4 * qU.toReal)) - qU.toReal * (y - vstar) ^ 2 := by
        intro y; dsimp [vstar]; field_simp [hq_pos.ne']; ring
      split_ifs at heval with hc1 hc2
      · injection heval with h'; subst h'
        have hh_le : h.toReal ≤ vstar := ((SInt.ble_iff_toReal_le _ _).mp hc1).trans hvI.1
        have hmono : aU.toReal + fU.toReal * x - qU.toReal * x ^ 2 ≤
            aU.toReal + fU.toReal * h.toReal - qU.toReal * h.toReal ^ 2 := by
          rw [hcsq x, hcsq h.toReal]
          have hsq : (h.toReal - vstar) ^ 2 ≤ (x - vstar) ^ 2 := by nlinarith [hx.2, hh_le]
          nlinarith [hq_pos, hsq]
        have hm := DInterval.mem_sub
          (DInterval.mem_add haI (DInterval.mem_mul hfI (pt_mem h)))
          (DInterval.mem_mul hqI (DInterval.mem_sq (pt_mem h)))
        exact hmono.trans hm.2
      · injection heval with h'; subst h'
        have hv_le : vstar ≤ l.toReal := hvI.2.trans ((SInt.ble_iff_toReal_le _ _).mp hc2)
        have hmono : aU.toReal + fU.toReal * x - qU.toReal * x ^ 2 ≤
            aU.toReal + fU.toReal * l.toReal - qU.toReal * l.toReal ^ 2 := by
          rw [hcsq x, hcsq l.toReal]
          have hsq : (l.toReal - vstar) ^ 2 ≤ (x - vstar) ^ 2 := by nlinarith [hx.1, hv_le]
          nlinarith [hq_pos, hsq]
        have hm := DInterval.mem_sub
          (DInterval.mem_add haI (DInterval.mem_mul hfI (pt_mem l)))
          (DInterval.mem_mul hqI (DInterval.mem_sq (pt_mem l)))
        exact hmono.trans hm.2
      · injection heval with h'; subst h'
        have hm := DInterval.mem_add haI
          (DInterval.mem_divPos hg4 (DInterval.mem_sq hfI) (DInterval.mem_mulNat 4 hqI))
        rw [Nat.cast_ofNat] at hm
        have htop : aU.toReal + fU.toReal * x - qU.toReal * x ^ 2 ≤
            aU.toReal + fU.toReal ^ 2 / (4 * qU.toReal) := by
          rw [hcsq x]
          have : 0 ≤ qU.toReal * (x - vstar) ^ 2 := by positivity
          linarith
        exact htop.trans hm.2

private theorem evalConcaveQuadHiDI_eq_none_iff (aU fU qU : URat) (l h : SInt) :
    evalConcaveQuadHiDI aU fU qU l h = none ↔
      ((DInterval.mulNat 2 (DInterval.ofURat qU)).posGuard &&
       (DInterval.mulNat 4 (DInterval.ofURat qU)).posGuard) = false := by
  unfold evalConcaveQuadHiDI
  dsimp only
  cases ((DInterval.mulNat 2 (DInterval.ofURat qU)).posGuard &&
         (DInterval.mulNat 4 (DInterval.ofURat qU)).posGuard)
  · simp
  · simp only [↓reduceIte]; split_ifs <;> simp

private theorem evalQuadSpecHiDI_sound {q : Panel039QuadSpec} {hI : DInterval} {out : SInt} {H : ℝ}
    (hh : hI.mem H) (heval : evalQuadSpecHiDI q hI = some out) :
    panel039QuadVal q H ≤ out.toReal := by
  unfold evalQuadSpecHiDI at heval
  by_cases hv : (q.a.valid && q.fPlus.valid && q.fMinus.valid && q.qBudget.pos) = true
  · simp only [hv, ↓reduceIte] at heval
    simp only [Bool.and_eq_true] at hv
    rcases hv with ⟨⟨⟨ha, hfp⟩, hfm⟩, hqb⟩
    unfold panel039QuadVal
    split_ifs with hH0
    · have hb_pos : SInt.ble SInt.zero hI.hi = true :=
        (SInt.ble_iff_toReal_le SInt.zero hI.hi).mpr (by rw [SInt.toReal_zero]; linarith [hh.2])
      simp only [hb_pos, ↓reduceIte] at heval
      have hH_mem : H ∈ Icc (SInt.maxZero hI.lo).toReal hI.hi.toReal := by
        rw [SInt.toReal_maxZero]; exact ⟨max_le hH0 hh.1, hh.2⟩
      cases hp : evalConcaveQuadHiDI q.a q.fPlus q.qBudget (SInt.maxZero hI.lo) hI.hi with
      | none =>
        rw [hp] at heval
        have hqf := (evalConcaveQuadHiDI_eq_none_iff _ _ _ _ _).mp hp
        have hn0 : evalConcaveQuadHiDI q.a q.fMinus q.qBudget
            (SInt.maxZero (SInt.negate hI.hi)) (SInt.negate hI.lo) = none :=
          (evalConcaveQuadHiDI_eq_none_iff _ _ _ _ _).mpr hqf
        rw [hn0, ite_self] at heval; cases heval
      | some p =>
        rw [hp] at heval
        have hp_le := evalConcaveQuadHiDI_sound ha hfp hqb hH_mem hp
        cases hno : (if SInt.ble SInt.zero (SInt.negate hI.lo) then
          evalConcaveQuadHiDI q.a q.fMinus q.qBudget (SInt.maxZero (SInt.negate hI.hi)) (SInt.negate hI.lo)
          else none) with
        | none => rw [hno] at heval; injection heval with h'; subst h'; exact hp_le
        | some n =>
          rw [hno] at heval; injection heval with h'; subst h'
          rw [SInt.toReal_max]; exact hp_le.trans (le_max_left _ _)
    · have hH_neg : H < 0 := lt_of_not_ge hH0
      have hb_neg : SInt.ble SInt.zero (SInt.negate hI.lo) = true :=
        (SInt.ble_iff_toReal_le SInt.zero (SInt.negate hI.lo)).mpr
          (by rw [SInt.toReal_zero, SInt.toReal_negate]; linarith [hh.1])
      simp only [hb_neg, ↓reduceIte] at heval
      have hmH_mem : -H ∈ Icc (SInt.maxZero (SInt.negate hI.hi)).toReal (SInt.negate hI.lo).toReal := by
        rw [SInt.toReal_maxZero, SInt.toReal_negate, SInt.toReal_negate]
        exact ⟨max_le (by linarith) (by linarith [hh.2]), by linarith [hh.1]⟩
      cases hn : evalConcaveQuadHiDI q.a q.fMinus q.qBudget
          (SInt.maxZero (SInt.negate hI.hi)) (SInt.negate hI.lo) with
      | none =>
        rw [hn] at heval
        have hqf := (evalConcaveQuadHiDI_eq_none_iff _ _ _ _ _).mp hn
        have hp0 : evalConcaveQuadHiDI q.a q.fPlus q.qBudget (SInt.maxZero hI.lo) hI.hi = none :=
          (evalConcaveQuadHiDI_eq_none_iff _ _ _ _ _).mpr hqf
        rw [hp0, ite_self] at heval; cases heval
      | some n =>
        rw [hn] at heval
        have hn_le := evalConcaveQuadHiDI_sound ha hfm hqb hmH_mem hn
        rw [neg_sq] at hn_le
        cases hpo : (if SInt.ble SInt.zero hI.hi then
          evalConcaveQuadHiDI q.a q.fPlus q.qBudget (SInt.maxZero hI.lo) hI.hi else none) with
        | none => rw [hpo] at heval; injection heval with h'; subst h'; exact hn_le
        | some p =>
          rw [hpo] at heval; injection heval with h'; subst h'
          rw [SInt.toReal_max]; exact hn_le.trans (le_max_right _ _)
  · simp only [hv, Bool.false_eq_true, ↓reduceIte] at heval; cases heval

private theorem maxQuadSpecsHiDI_sound {hI : DInterval} {H : ℝ} (hh : hI.mem H) :
    ∀ {qs : List Panel039QuadSpec} {out : SInt},
      maxQuadSpecsHiDI hI qs = some out → maxQuadSpecsReal H qs ≤ out.toReal
  | [], _, h => by simp [maxQuadSpecsHiDI] at h
  | [q], out, h => by
    unfold maxQuadSpecsHiDI maxQuadSpecsReal at *
    exact evalQuadSpecHiDI_sound hh h
  | q :: q2 :: rest, out, h => by
    unfold maxQuadSpecsHiDI at h
    unfold maxQuadSpecsReal
    cases hv1 : evalQuadSpecHiDI q hI with
    | none => rw [hv1] at h; simp at h
    | some v1 =>
      rw [hv1] at h
      cases hv2 : maxQuadSpecsHiDI hI (q2 :: rest) with
      | none => rw [hv2] at h; simp at h
      | some v2 =>
        rw [hv2] at h; injection h with h'; subst h'
        rw [SInt.toReal_max]
        exact max_le_max (evalQuadSpecHiDI_sound hh hv1) (maxQuadSpecsHiDI_sound hh hv2)

theorem quadraticCapPanel039DI_sound {hI : DInterval} {out : SInt} {H : ℝ}
    (hh : hI.mem H) (heval : quadraticCapPanel039DI hI = some out) :
    min (1199477 / 500000 : ℝ) ((15000 / 4985 : ℝ) * panel039QuadMax H) ≤ out.toReal := by
  unfold quadraticCapPanel039DI at heval
  cases hmq : maxQuadSpecsHiDI hI panel039QuadSpecs with
  | none => rw [hmq] at heval; simp at heval
  | some bestQ =>
    rw [hmq] at heval; injection heval with h'; subst h'
    rw [SInt.toReal_min]
    have hdCap : (1199477 / 500000 : ℝ) ≤ (DInterval.ofURat ⟨1199477, 500000⟩).hi.toReal := by
      have hm := (DInterval.mem_ofURat (q := ⟨1199477, 500000⟩) (by decide)).2
      simpa [URat.toReal] using hm
    have hq_le : panel039QuadMax H ≤ bestQ.toReal := maxQuadSpecsHiDI_sound hh hmq
    have hsc_m := DInterval.mem_mul (DInterval.mem_ofURat (q := ⟨15000, 4985⟩) (by decide))
      (pt_mem bestQ)
    have hsc_le : (15000 / 4985 : ℝ) * panel039QuadMax H ≤
        (DInterval.mul (DInterval.ofURat ⟨15000, 4985⟩) ⟨bestQ, bestQ⟩).hi.toReal := by
      have h1 : (15000 / 4985 : ℝ) * panel039QuadMax H ≤
          (⟨15000, 4985⟩ : URat).toReal * bestQ.toReal := by
        unfold URat.toReal; push_cast; linarith [hq_le]
      exact h1.trans hsc_m.2
    exact min_le_min hdCap hsc_le

theorem boundedCubicLoDI_sound {sI : DInterval} {aS out : SInt} {w m3 : ℝ}
    (h : boundedCubicLoDI sI aS = some out) (hw : sI.mem w) (_hw_nn : 0 ≤ w)
    (hzero : aS.toReal = 0 → w = 0 ∧ m3 = 0)
    (hpos : 0 < aS.toReal → w ^ 2 / aS.toReal - aS.toReal * w ≤ m3) :
    out.toReal ≤ m3 := by
  unfold boundedCubicLoDI at h
  cases haneg : SInt.blt aS SInt.zero with
  | true => rw [haneg] at h; simp at h
  | false =>
    rw [haneg] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
    by_cases hz : Nat.beq aS.mag 0 = true
    · simp only [hz, ↓reduceIte] at h
      by_cases hs0 : SInt.ble sI.hi SInt.zero = true
      · simp only [hs0, ↓reduceIte, Option.some.injEq] at h; subst h
        have ha0 : aS.toReal = 0 := by
          rcases aS with ⟨neg, mag⟩
          have hm0 : mag = 0 := Nat.eq_of_beq_eq_true hz
          subst hm0; simp [SInt.toReal, SInt.toInt]
        rw [SInt.toReal_zero, (hzero ha0).2]
      · simp [hs0] at h
    · simp only [hz, Bool.false_eq_true, ↓reduceIte] at h
      set aPt : DInterval := ⟨aS, aS⟩
      cases hap : aPt.posGuard with
      | false => rw [hap] at h; simp at h
      | true =>
        rw [hap] at h; simp only [↓reduceIte] at h
        set a := aS.toReal
        have ha_pos : 0 < a := (DInterval.posGuard_iff aPt).mp hap
        have hm3_ge := hpos ha_pos
        have ha2_m : (DInterval.divNat (DInterval.sq aPt) 2).mem (a ^ 2 / 2) :=
          DInterval.mem_divNat (DInterval.mem_sq (pt_mem aS)) (by decide)
        have hcsq : ∀ y : ℝ, y ^ 2 / a - a * y = (y - a ^ 2 / 2) ^ 2 / a - a ^ 3 / 4 := by
          intro y; field_simp [ha_pos.ne']; ring
        by_cases hc1 : SInt.ble sI.hi (DInterval.divNat (DInterval.sq aPt) 2).lo = true
        · simp only [hc1, ↓reduceIte, Option.some.injEq] at h; subst h
          have hhi_le : sI.hi.toReal ≤ a ^ 2 / 2 :=
            ((SInt.ble_iff_toReal_le _ _).mp hc1).trans ha2_m.1
          have hmono : sI.hi.toReal ^ 2 / a - a * sI.hi.toReal ≤ w ^ 2 / a - a * w := by
            rw [hcsq sI.hi.toReal, hcsq w]
            have hsq : (sI.hi.toReal - a ^ 2 / 2) ^ 2 ≤ (w - a ^ 2 / 2) ^ 2 := by
              nlinarith [hw.2, hhi_le]
            linarith [div_le_div_of_nonneg_right hsq ha_pos.le]
          have hm := DInterval.mem_sub
            (DInterval.mem_divPos hap (DInterval.mem_sq (pt_mem sI.hi)) (pt_mem aS))
            (DInterval.mem_mul (pt_mem aS) (pt_mem sI.hi))
          exact hm.1.trans (hmono.trans hm3_ge)
        · simp only [hc1, Bool.false_eq_true, ↓reduceIte] at h
          by_cases hc2 : SInt.ble (DInterval.divNat (DInterval.sq aPt) 2).hi sI.lo = true
          · simp only [hc2, ↓reduceIte, Option.some.injEq] at h; subst h
            have hlo_ge : a ^ 2 / 2 ≤ sI.lo.toReal :=
              ha2_m.2.trans ((SInt.ble_iff_toReal_le _ _).mp hc2)
            have hmono : sI.lo.toReal ^ 2 / a - a * sI.lo.toReal ≤ w ^ 2 / a - a * w := by
              rw [hcsq sI.lo.toReal, hcsq w]
              have hsq : (sI.lo.toReal - a ^ 2 / 2) ^ 2 ≤ (w - a ^ 2 / 2) ^ 2 := by
                nlinarith [hw.1, hlo_ge]
              linarith [div_le_div_of_nonneg_right hsq ha_pos.le]
            have hm := DInterval.mem_sub
              (DInterval.mem_divPos hap (DInterval.mem_sq (pt_mem sI.lo)) (pt_mem aS))
              (DInterval.mem_mul (pt_mem aS) (pt_mem sI.lo))
            exact hm.1.trans (hmono.trans hm3_ge)
          · simp only [hc2, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h; subst h
            have hm := DInterval.mem_neg
              (DInterval.mem_divNat (DInterval.mem_pow (pt_mem aS) 3) (by decide : 1 ≤ 4))
            rw [Nat.cast_ofNat] at hm
            have hbot : -(a ^ 3 / 4) ≤ w ^ 2 / a - a * w := by
              rw [hcsq w]
              have : 0 ≤ (w - a ^ 2 / 2) ^ 2 / a := by positivity
              linarith
            exact hm.1.trans (hbot.trans hm3_ge)

theorem cubicUpperHiDI_sound {sI : DInterval} {oS out : SInt} {w m3 : ℝ}
    (h : cubicUpperHiDI sI oS = some out) (hw : sI.mem w) (_hw_nn : 0 ≤ w)
    (hzero : oS.toReal = 0 → w = 0 ∧ m3 = 0)
    (hpos : 0 < oS.toReal → m3 ≤ oS.toReal * w - w ^ 2 / oS.toReal) :
    m3 ≤ out.toReal := by
  unfold cubicUpperHiDI at h
  cases honeg : SInt.blt oS SInt.zero with
  | true => rw [honeg] at h; simp at h
  | false =>
    rw [honeg] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
    by_cases hz : Nat.beq oS.mag 0 = true
    · simp only [hz, ↓reduceIte] at h
      by_cases hs0 : SInt.ble sI.hi SInt.zero = true
      · simp only [hs0, ↓reduceIte, Option.some.injEq] at h; subst h
        have ho0 : oS.toReal = 0 := by
          rcases oS with ⟨neg, mag⟩
          have hm0 : mag = 0 := Nat.eq_of_beq_eq_true hz
          subst hm0; simp [SInt.toReal, SInt.toInt]
        rw [SInt.toReal_zero, (hzero ho0).2]
      · simp [hs0] at h
    · simp only [hz, Bool.false_eq_true, ↓reduceIte] at h
      set oPt : DInterval := ⟨oS, oS⟩
      cases hop : oPt.posGuard with
      | false => rw [hop] at h; simp at h
      | true =>
        rw [hop] at h; simp only [↓reduceIte] at h
        set o := oS.toReal
        have ho_pos : 0 < o := (DInterval.posGuard_iff oPt).mp hop
        have hm3_le := hpos ho_pos
        have ho2_m : (DInterval.divNat (DInterval.sq oPt) 2).mem (o ^ 2 / 2) :=
          DInterval.mem_divNat (DInterval.mem_sq (pt_mem oS)) (by decide)
        have hcsq : ∀ y : ℝ, o * y - y ^ 2 / o = o ^ 3 / 4 - (y - o ^ 2 / 2) ^ 2 / o := by
          intro y; field_simp [ho_pos.ne']; ring
        by_cases hc1 : SInt.ble sI.hi (DInterval.divNat (DInterval.sq oPt) 2).lo = true
        · simp only [hc1, ↓reduceIte, Option.some.injEq] at h; subst h
          have hhi_le : sI.hi.toReal ≤ o ^ 2 / 2 :=
            ((SInt.ble_iff_toReal_le _ _).mp hc1).trans ho2_m.1
          have hmono : o * w - w ^ 2 / o ≤ o * sI.hi.toReal - sI.hi.toReal ^ 2 / o := by
            rw [hcsq w, hcsq sI.hi.toReal]
            have hsq : (sI.hi.toReal - o ^ 2 / 2) ^ 2 ≤ (w - o ^ 2 / 2) ^ 2 := by
              nlinarith [hw.2, hhi_le]
            linarith [div_le_div_of_nonneg_right hsq ho_pos.le]
          have hm := DInterval.mem_sub
            (DInterval.mem_mul (pt_mem oS) (pt_mem sI.hi))
            (DInterval.mem_divPos hop (DInterval.mem_sq (pt_mem sI.hi)) (pt_mem oS))
          exact hm3_le.trans (hmono.trans hm.2)
        · simp only [hc1, Bool.false_eq_true, ↓reduceIte] at h
          by_cases hc2 : SInt.ble (DInterval.divNat (DInterval.sq oPt) 2).hi sI.lo = true
          · simp only [hc2, ↓reduceIte, Option.some.injEq] at h; subst h
            have hlo_ge : o ^ 2 / 2 ≤ sI.lo.toReal :=
              ho2_m.2.trans ((SInt.ble_iff_toReal_le _ _).mp hc2)
            have hmono : o * w - w ^ 2 / o ≤ o * sI.lo.toReal - sI.lo.toReal ^ 2 / o := by
              rw [hcsq w, hcsq sI.lo.toReal]
              have hsq : (sI.lo.toReal - o ^ 2 / 2) ^ 2 ≤ (w - o ^ 2 / 2) ^ 2 := by
                nlinarith [hw.1, hlo_ge]
              linarith [div_le_div_of_nonneg_right hsq ho_pos.le]
            have hm := DInterval.mem_sub
              (DInterval.mem_mul (pt_mem oS) (pt_mem sI.lo))
              (DInterval.mem_divPos hop (DInterval.mem_sq (pt_mem sI.lo)) (pt_mem oS))
            exact hm3_le.trans (hmono.trans hm.2)
          · simp only [hc2, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h; subst h
            have hm := DInterval.mem_divNat (DInterval.mem_pow (pt_mem oS) 3) (by decide : 1 ≤ 4)
            rw [Nat.cast_ofNat] at hm
            have htop : o * w - w ^ 2 / o ≤ o ^ 3 / 4 := by
              rw [hcsq w]
              have : 0 ≤ (w - o ^ 2 / 2) ^ 2 / o := by positivity
              linarith
            exact hm3_le.trans (htop.trans hm.2)

theorem concave4DI_sound {vInt aa : DInterval} {v a : ℝ}
    (hv : vInt.mem v) (ha : aa.mem a) :
    (concave4DI vInt aa).mem (3 * a ^ 2 * v - 3 * v ^ 2) := by
  unfold concave4DI
  dsimp only
  have ha2_3 := DInterval.mem_mulNat 3 (DInterval.mem_sq ha)
  have ha2_half := DInterval.mem_divNat (DInterval.mem_sq ha) (by decide : 1 ≤ 2)
  rw [Nat.cast_ofNat] at ha2_3 ha2_half
  have heval : ∀ {x : ℝ} {xPt : DInterval}, xPt.mem x →
      (DInterval.sub (DInterval.mul (DInterval.mulNat 3 (DInterval.sq aa)) xPt)
        (DInterval.mulNat 3 (DInterval.sq xPt))).mem (3 * a ^ 2 * x - 3 * x ^ 2) := by
    intro x xPt hx
    have hm := DInterval.mem_sub (DInterval.mem_mul ha2_3 hx)
      (DInterval.mem_mulNat 3 (DInterval.mem_sq hx))
    simpa [mul_assoc] using hm
  constructor
  · dsimp only
    rw [SInt.toReal_min]
    have hmin_ends := concave_quad_ge_min_endpoints 0 (a ^ 2) (L := vInt.lo.toReal) (R := vInt.hi.toReal) hv
    have hm3 := mul_le_mul_of_nonneg_left hmin_ends (by norm_num : (0 : ℝ) ≤ 3)
    rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 3)] at hm3
    have hrw : ∀ x : ℝ, 3 * (0 + a ^ 2 * x - x ^ 2) = 3 * a ^ 2 * x - 3 * x ^ 2 := fun _ => by ring
    rw [hrw, hrw, hrw] at hm3
    exact (min_le_min (heval (pt_mem vInt.lo)).1 (heval (pt_mem vInt.hi)).1).trans hm3
  · dsimp only
    have hcsq : ∀ x : ℝ, 3 * a ^ 2 * x - 3 * x ^ 2 = 3 * a ^ 4 / 4 - 3 * (x - a ^ 2 / 2) ^ 2 := by
      intro x; ring
    split_ifs with hc1 hc2
    · have hhi_le : vInt.hi.toReal ≤ a ^ 2 / 2 :=
        ((SInt.ble_iff_toReal_le _ _).mp hc1).trans ha2_half.1
      have hmono : 3 * a ^ 2 * v - 3 * v ^ 2 ≤ 3 * a ^ 2 * vInt.hi.toReal - 3 * vInt.hi.toReal ^ 2 := by
        rw [hcsq v, hcsq vInt.hi.toReal]
        nlinarith [hv.2, hhi_le]
      exact hmono.trans (heval (pt_mem vInt.hi)).2
    · have hlo_ge : a ^ 2 / 2 ≤ vInt.lo.toReal :=
        ha2_half.2.trans ((SInt.ble_iff_toReal_le _ _).mp hc2)
      have hmono : 3 * a ^ 2 * v - 3 * v ^ 2 ≤ 3 * a ^ 2 * vInt.lo.toReal - 3 * vInt.lo.toReal ^ 2 := by
        rw [hcsq v, hcsq vInt.lo.toReal]
        nlinarith [hv.1, hlo_ge]
      exact hmono.trans (heval (pt_mem vInt.lo)).2
    · have hm := DInterval.mem_divNat (DInterval.mem_mulNat 3 (DInterval.mem_pow ha 4)) (by decide : 1 ≤ 4)
      rw [Nat.cast_ofNat, Nat.cast_ofNat] at hm
      have htop : 3 * a ^ 2 * v - 3 * v ^ 2 ≤ 3 * a ^ 4 / 4 := by
        rw [hcsq v]; nlinarith [sq_nonneg (v - a ^ 2 / 2)]
      exact htop.trans hm.2

/-! ## 4. Bennett MGF, Incoming Per-Count Hybrid Envelope, and Centered Binomial–Gaussian MVT -/

theorem oneSidedMgfM_le_bennett {B t w : ℝ} (hB : 0 < B) (ht : 0 ≤ t) (hw : 0 ≤ w) :
    oneSidedMgfM B t w ≤ 1 + w / B ^ 2 * (Real.exp (t * B) - 1 - t * B) := by
  unfold oneSidedMgfM
  have hden_pos : 0 < B ^ 2 + w := by positivity
  rw [div_le_iff₀ hden_pos]
  have hrem_neg := exp_sub_one_sub_eq_sq_mul_expQuadRemainder (-(t * w) / B)
  have hrem_pos := exp_sub_one_sub_eq_sq_mul_expQuadRemainder (t * B)
  have harg_eq : -t * w / B = -(t * w) / B := by ring
  rw [harg_eq]
  have hmono : expQuadRemainder (-(t * w) / B) ≤ expQuadRemainder (t * B) := by
    apply expQuadRemainder_mono
    have : -(t * w) / B ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by nlinarith) hB.le
    linarith [mul_nonneg ht hB.le]
  have hneg_le :
      B ^ 2 * Real.exp (-(t * w) / B) ≤
        B ^ 2 - B * t * w + t ^ 2 * w ^ 2 * expQuadRemainder (t * B) := by
    have hsq : B ^ 2 * (-(t * w) / B) ^ 2 = t ^ 2 * w ^ 2 := by field_simp [hB.ne']
    have hlin : B ^ 2 * (-(t * w) / B) = -(B * t * w) := by field_simp [hB.ne']
    have hm0 : B ^ 2 * Real.exp (-(t * w) / B) - B ^ 2 - B ^ 2 * (-(t * w) / B) =
        (B ^ 2 * (-(t * w) / B) ^ 2) * expQuadRemainder (-(t * w) / B) := by
      linear_combination B ^ 2 * hrem_neg
    rw [hsq, hlin] at hm0
    have hm1 : B ^ 2 * Real.exp (-(t * w) / B) =
        B ^ 2 - B * t * w + t ^ 2 * w ^ 2 * expQuadRemainder (-(t * w) / B) := by
      linarith [hm0]
    rw [hm1]
    have hm2 := mul_le_mul_of_nonneg_left hmono (by positivity : 0 ≤ t ^ 2 * w ^ 2)
    linarith
  have hpos_eq :
      w * Real.exp (t * B) = w + w * t * B + w * t ^ 2 * B ^ 2 * expQuadRemainder (t * B) := by
    nlinarith [hrem_pos, show (t * B) ^ 2 = t ^ 2 * B ^ 2 by ring]
  have hrhs_eq :
      (1 + w / B ^ 2 * (Real.exp (t * B) - 1 - t * B)) * (B ^ 2 + w) =
        B ^ 2 + w + w * (B ^ 2 + w) * t ^ 2 * expQuadRemainder (t * B) := by
    have htB : Real.exp (t * B) - 1 - t * B = t ^ 2 * B ^ 2 * expQuadRemainder (t * B) := by
      nlinarith [hrem_pos, show (t * B) ^ 2 = t ^ 2 * B ^ 2 by ring]
    rw [htB]
    have hcancel : w / B ^ 2 * (t ^ 2 * B ^ 2 * expQuadRemainder (t * B)) =
        w * t ^ 2 * expQuadRemainder (t * B) := by field_simp [hB.ne']
    rw [hcancel]; ring
  linarith [hneg_le, hpos_eq, hrhs_eq,
    show B ^ 2 - B * t * w + t ^ 2 * w ^ 2 * expQuadRemainder (t * B) +
      (w + w * t * B + w * t ^ 2 * B ^ 2 * expQuadRemainder (t * B)) =
      B ^ 2 + w + w * (B ^ 2 + w) * t ^ 2 * expQuadRemainder (t * B) by ring]

theorem maxMgfHiDI_sound {j : Nat} (hj : j ≤ 5) {r0S r1S : SInt} {alI ahI : DInterval}
    {al ah α : ℝ} (halI : alI.mem al) (hahI : ahI.mem ah)
    (hal0 : 0 ≤ al) (hah1 : ah ≤ 1) (hα : α ∈ Icc al ah)
    (hr0_nn : 0 ≤ r0S.toReal) (hr1_nn : 0 ≤ r1S.toReal) :
    (1 + r0S.toReal * (1 - α)) ^ (5 - j) * (1 + r1S.toReal * α) ^ j ≤
      (maxMgfHiDI j r0S r1S alI ahI).toReal := by
  set r0 := r0S.toReal
  set r1 := r1S.toReal
  let f : ℝ → ℝ := fun x => (1 + r0 * (1 - x)) ^ (5 - j) * (1 + r1 * x) ^ j
  let evalAt := fun aa : DInterval =>
    (DInterval.mul
      (DInterval.pow (DInterval.add (DInterval.ofNat 1)
        (DInterval.mul ⟨r0S, r0S⟩ (DInterval.sub (DInterval.ofNat 1) aa))) (Nat.sub 5 j))
      (DInterval.pow (DInterval.add (DInterval.ofNat 1) (DInterval.mul ⟨r1S, r1S⟩ aa)) j)).hi
  have heval_le : ∀ {x : ℝ} {aa : DInterval}, aa.mem x → f x ≤ (evalAt aa).toReal := by
    intro x aa haa
    have hm := DInterval.mem_mul
      (DInterval.mem_pow (DInterval.mem_add (DInterval.mem_ofNat 1)
        (DInterval.mem_mul (pt_mem r0S) (DInterval.mem_sub (DInterval.mem_ofNat 1) haa))) (5 - j))
      (DInterval.mem_pow (DInterval.mem_add (DInterval.mem_ofNat 1)
        (DInterval.mem_mul (pt_mem r1S) haa)) j)
    change f x ≤ ((DInterval.mul
      (DInterval.pow (DInterval.add (DInterval.ofNat 1)
        (DInterval.mul ⟨r0S, r0S⟩ (DInterval.sub (DInterval.ofNat 1) aa))) (5 - j))
      (DInterval.pow (DInterval.add (DInterval.ofNat 1) (DInterval.mul ⟨r1S, r1S⟩ aa)) j)).hi).toReal
    simpa [f] using hm.2
  set baseHi := SInt.max (evalAt alI) (evalAt ahI)
  have hbase_ge_al : f al ≤ baseHi.toReal := by
    dsimp [baseHi]; rw [SInt.toReal_max]; exact (heval_le halI).trans (le_max_left _ _)
  have hbase_ge_ah : f ah ≤ baseHi.toReal := by
    dsimp [baseHi]; rw [SInt.toReal_max]; exact (heval_le hahI).trans (le_max_right _ _)
  have hα0 : 0 ≤ α := hal0.trans hα.1
  have hα1 : α ≤ 1 := hα.2.trans hah1
  have hres_ge_base : baseHi.toReal ≤ (maxMgfHiDI j r0S r1S alI ahI).toReal := by
    unfold maxMgfHiDI
    dsimp only [evalAt, baseHi]
    split_ifs <;> simp [SInt.toReal_max]
  rcases Nat.eq_zero_or_pos j with rfl | hj_pos
  · have hle_al : f α ≤ f al := by
      dsimp [f]; simp only [pow_zero, mul_one]
      exact pow_le_pow_left₀ (by nlinarith) (by nlinarith [hα.1]) 5
    exact hle_al.trans (hbase_ge_al.trans hres_ge_base)
  rcases eq_or_lt_of_le hj with rfl | hj_lt
  · have hle_ah : f α ≤ f ah := by
      dsimp [f]; simp only [pow_zero, one_mul]
      exact pow_le_pow_left₀ (by nlinarith) (by nlinarith [hα.2]) 5
    exact hle_ah.trans (hbase_ge_ah.trans hres_ge_base)
  rcases eq_or_lt_of_le hr0_nn with hr00 | hr0_pos
  · have hle_ah : f α ≤ f ah := by
      dsimp [f]; rw [← hr00]; simp only [zero_mul, add_zero, one_pow, one_mul]
      exact pow_le_pow_left₀ (by nlinarith) (by nlinarith [hα.2]) j
    exact hle_ah.trans (hbase_ge_ah.trans hres_ge_base)
  rcases eq_or_lt_of_le hr1_nn with hr10 | hr1_pos
  · have hle_al : f α ≤ f al := by
      dsimp [f]; rw [← hr10]; simp only [zero_mul, add_zero, one_pow, mul_one]
      exact pow_le_pow_left₀ (by nlinarith) (by nlinarith [hα.1]) (5 - j)
    exact hle_al.trans (hbase_ge_al.trans hres_ge_base)
  have hdf : ∀ x : ℝ, HasDerivAt f
      ((1 + r0 * (1 - x)) ^ (5 - j - 1) * (1 + r1 * x) ^ (j - 1) *
        ((j : ℝ) * r1 * (1 + r0) - ((5 - j : ℕ) : ℝ) * r0 - 5 * (r0 * r1) * x)) x := by
    intro x
    have hd1 : HasDerivAt (fun y : ℝ => (1 + r0 * (1 - y)) ^ (5 - j))
        (-(((5 - j : ℕ) : ℝ) * r0) * (1 + r0 * (1 - x)) ^ (5 - j - 1)) x := by
      have hin : HasDerivAt (fun y : ℝ => 1 + r0 * (1 - y)) (-r0) x := by
        simpa using (((hasDerivAt_id x).const_sub 1).const_mul r0).const_add 1
      exact (hin.pow (5 - j)).congr_deriv (by ring)
    have hd2 : HasDerivAt (fun y : ℝ => (1 + r1 * y) ^ j)
        ((j : ℝ) * r1 * (1 + r1 * x) ^ (j - 1)) x := by
      have hin : HasDerivAt (fun y : ℝ => 1 + r1 * y) r1 x := by
        simpa using ((hasDerivAt_id x).const_mul r1).const_add 1
      exact (hin.pow j).congr_deriv (by ring)
    refine (hd1.mul hd2).congr_deriv ?_
    have hj1 : j = (j - 1) + 1 := by omega
    have h5j1 : 5 - j = (5 - j - 1) + 1 := by omega
    have hpj : (1 + r1 * x) ^ j = (1 + r1 * x) ^ (j - 1) * (1 + r1 * x) := by
      conv_lhs => rw [hj1, pow_succ]
    have hp5j : (1 + r0 * (1 - x)) ^ (5 - j) =
        (1 + r0 * (1 - x)) ^ (5 - j - 1) * (1 + r0 * (1 - x)) := by
      conv_lhs => rw [h5j1, pow_succ]
    have hcast : ((5 - j : ℕ) : ℝ) + (j : ℝ) = 5 := by
      rw [Nat.cast_sub hj_lt.le]; push_cast; ring
    rw [hpj, hp5j]
    linear_combination (-(1 + r0 * (1 - x)) ^ (5 - j - 1) * (1 + r1 * x) ^ (j - 1) * r0 * r1 * x) * hcast
  set astar := ((j : ℝ) * r1 * (1 + r0) - ((5 - j : ℕ) : ℝ) * r0) / (5 * (r0 * r1))
  have hmono_left : ∀ {L R : ℝ}, 0 ≤ L → R ≤ 1 → R ≤ astar → MonotoneOn f (Icc L R) := by
    intro L R hL0 hR1 hRa
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc L R)
      (fun x _ => (hdf x).continuousAt.continuousWithinAt)
      (fun x _ => (hdf x).hasDerivWithinAt) fun x hx => ?_
    have hxi := interior_subset hx
    have hx0 : 0 ≤ 1 + r0 * (1 - x) := by nlinarith [hxi.2, hR1]
    have hx1 : 0 ≤ 1 + r1 * x := by nlinarith [hxi.1, hL0]
    have hlin : 0 ≤ (j : ℝ) * r1 * (1 + r0) - ((5 - j : ℕ) : ℝ) * r0 - 5 * (r0 * r1) * x := by
      have hxa : x ≤ astar := hxi.2.trans hRa
      have hmul := (le_div_iff₀ (by positivity : 0 < 5 * (r0 * r1))).mp hxa
      linarith
    exact mul_nonneg (mul_nonneg (pow_nonneg hx0 _) (pow_nonneg hx1 _)) hlin
  have hanti_right : ∀ {L R : ℝ}, 0 ≤ L → R ≤ 1 → astar ≤ L → AntitoneOn f (Icc L R) := by
    intro L R hL0 hR1 haL
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc L R)
      (fun x _ => (hdf x).continuousAt.continuousWithinAt)
      (fun x _ => (hdf x).hasDerivWithinAt) fun x hx => ?_
    have hxi := interior_subset hx
    have hx0 : 0 ≤ 1 + r0 * (1 - x) := by nlinarith [hxi.2, hR1]
    have hx1 : 0 ≤ 1 + r1 * x := by nlinarith [hxi.1, hL0]
    have hlin : (j : ℝ) * r1 * (1 + r0) - ((5 - j : ℕ) : ℝ) * r0 - 5 * (r0 * r1) * x ≤ 0 := by
      have hxa : astar ≤ x := haL.trans hxi.1
      have hmul := (div_le_iff₀ (by positivity : 0 < 5 * (r0 * r1))).mp hxa
      linarith
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (pow_nonneg hx0 _) (pow_nonneg hx1 _)) hlin
  rcases le_or_gt astar al with ha_le_al | hal_lt_a
  · have hle : f α ≤ f al :=
      hanti_right hal0 hah1 ha_le_al ⟨le_rfl, hα.1.trans hα.2⟩ hα hα.1
    exact hle.trans (hbase_ge_al.trans hres_ge_base)
  rcases le_or_gt ah astar with hah_le_a | ha_lt_ah
  · have hle : f α ≤ f ah :=
      hmono_left hal0 hah1 hah_le_a hα ⟨hα.1.trans hα.2, le_rfl⟩ hα.2
    exact hle.trans (hbase_ge_ah.trans hres_ge_base)
  unfold maxMgfHiDI
  dsimp only
  have hr0_pg : (⟨r0S, r0S⟩ : DInterval).posGuard = true := (DInterval.posGuard_iff _).mpr hr0_pos
  have hr1_pg : (⟨r1S, r1S⟩ : DInterval).posGuard = true := (DInterval.posGuard_iff _).mpr hr1_pos
  simp only [hr0_pg, hr1_pg, Bool.and_self, ↓reduceIte]
  set den := DInterval.mulNat 5 (DInterval.mul ⟨r0S, r0S⟩ ⟨r1S, r1S⟩)
  have hden_m : den.mem (5 * (r0 * r1)) := by
    simpa using DInterval.mem_mulNat 5 (DInterval.mem_mul (pt_mem r0S) (pt_mem r1S))
  by_cases hden_pg : den.posGuard = true
  · simp only [hden_pg, ↓reduceIte]
    set num := DInterval.sub
      (DInterval.mul (DInterval.mulNat j ⟨r1S, r1S⟩) (DInterval.add (DInterval.ofNat 1) ⟨r0S, r0S⟩))
      (DInterval.mulNat (Nat.sub 5 j) ⟨r0S, r0S⟩)
    set st := DInterval.divPos num den
    have hnum_m : num.mem ((j : ℝ) * r1 * (1 + r0) - ((5 - j : ℕ) : ℝ) * r0) := by
      have hm := DInterval.mem_sub
        (DInterval.mem_mul (DInterval.mem_mulNat j (pt_mem r1S))
          (DInterval.mem_add (DInterval.mem_ofNat 1) (pt_mem r0S)))
        (DInterval.mem_mulNat (5 - j) (pt_mem r0S))
      change (DInterval.sub
        (DInterval.mul (DInterval.mulNat j ⟨r1S, r1S⟩) (DInterval.add (DInterval.ofNat 1) ⟨r0S, r0S⟩))
        (DInterval.mulNat (5 - j) ⟨r0S, r0S⟩)).mem _
      simpa [mul_assoc] using hm
    have hst_m : st.mem astar := DInterval.mem_divPos hden_pg hnum_m hden_m
    have hb_in : (SInt.ble alI.lo st.hi && SInt.ble st.lo ahI.hi) = true := by
      rw [Bool.and_eq_true, SInt.ble_iff_toReal_le, SInt.ble_iff_toReal_le]
      exact ⟨by linarith [halI.1, hst_m.2], by linarith [hst_m.1, hahI.2]⟩
    simp only [hb_in, ↓reduceIte, SInt.toReal_max]
    have hclamp_m : (⟨SInt.max alI.lo st.lo, SInt.min ahI.hi st.hi⟩ : DInterval).mem astar := by
      constructor
      · dsimp; rw [SInt.toReal_max]; exact max_le (halI.1.trans hal_lt_a.le) hst_m.1
      · dsimp; rw [SInt.toReal_min]; exact le_min (ha_lt_ah.le.trans hahI.2) hst_m.2
    have hle_star : f α ≤ f astar := by
      rcases le_or_gt α astar with h1 | h2
      · exact hmono_left hal0 (ha_lt_ah.le.trans hah1) le_rfl ⟨hα.1, h1⟩ ⟨hal_lt_a.le, le_rfl⟩ h1
      · exact hanti_right (hal0.trans hal_lt_a.le) hah1 le_rfl ⟨le_rfl, ha_lt_ah.le⟩ ⟨h2.le, hα.2⟩ h2.le
    exact hle_star.trans ((heval_le hclamp_m).trans (le_max_right _ _))
  · simp only [hden_pg, Bool.false_eq_true, ↓reduceIte, SInt.toReal_max]
    have hhull_m : (⟨alI.lo, ahI.hi⟩ : DInterval).mem α :=
      ⟨halI.1.trans hα.1, hα.2.trans hahI.2⟩
    exact (heval_le hhull_m).trans (le_max_right _ _)

/-- 1D Cantelli derivative bound on `u ↦ v / (v + ((j - k) - u)^2)` across `u ∈ [ul, uh]`. -/
private theorem cantelli_u_sub_le_lip {v jk ul uh u lip : ℝ}
    (hv : 0 ≤ v) (_hdh_pos : 0 < jk - ul) (hdl_pos : 0 < jk - uh)
    (hu : u ∈ Icc ul uh)
    (hlip : ∀ d ∈ Icc (jk - uh) (jk - ul), 2 * v * d / (v + d ^ 2) ^ 2 ≤ lip) :
    v / (v + (jk - u) ^ 2) - v / (v + (jk - ul) ^ 2) ≤ lip * (u - ul) := by
  let g : ℝ → ℝ := fun x => v / (v + (jk - x) ^ 2) - lip * x
  let g' : ℝ → ℝ := fun x => 2 * v * (jk - x) / (v + (jk - x) ^ 2) ^ 2 - lip
  have hanti : AntitoneOn g (Icc ul u) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := g') (convex_Icc ul u) ?_ ?_ ?_
    · intro x hx
      have hden_ne : v + (jk - x) ^ 2 ≠ 0 := (add_pos_of_nonneg_of_pos hv
        (sq_pos_of_pos (by linarith [hx.2, hu.2, hdl_pos]))).ne'
      dsimp [g]
      exact ((ContinuousAt.div continuousAt_const
        (continuousAt_const.add ((continuousAt_const.sub continuousAt_id).pow 2)) hden_ne).sub
        (continuousAt_const.mul continuousAt_id)).continuousWithinAt
    · intro x hx
      have hxi := interior_subset hx
      have hden_ne : v + (jk - x) ^ 2 ≠ 0 := (add_pos_of_nonneg_of_pos hv
        (sq_pos_of_pos (by linarith [hxi.2, hu.2, hdl_pos]))).ne'
      have hd1 : HasDerivAt (fun y : ℝ => v + (jk - y) ^ 2) (-2 * (jk - x)) x := by
        have hin : HasDerivAt (fun y : ℝ => jk - y) (-1) x := (hasDerivAt_id x).const_sub jk
        exact ((hin.pow 2).const_add v).congr_deriv (by ring)
      have hdq : HasDerivAt (fun y : ℝ => v / (v + (jk - y) ^ 2))
          (2 * v * (jk - x) / (v + (jk - x) ^ 2) ^ 2) x := by
        have hrew : (fun y : ℝ => v / (v + (jk - y) ^ 2)) = fun y => v * (v + (jk - y) ^ 2)⁻¹ := by
          funext y; ring
        rw [hrew]
        exact ((hd1.inv hden_ne).const_mul v).congr_deriv (by ring)
      have hdlip : HasDerivAt (fun y : ℝ => lip * y) lip x := by
        simpa using (hasDerivAt_id x).const_mul lip
      exact (hdq.sub hdlip).hasDerivWithinAt
    · intro x hx
      have hxi := interior_subset hx
      have hd_mem : jk - x ∈ Icc (jk - uh) (jk - ul) :=
        ⟨by linarith [hxi.2, hu.2], by linarith [hxi.1]⟩
      linarith [hlip (jk - x) hd_mem]
  have hle := hanti ⟨le_rfl, hu.1⟩ ⟨hu.1, le_rfl⟩ hu.1
  dsimp [g] at hle; linarith

private theorem buildIncProductsDI_sound {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {hiI qLo plLo o0 a1 ulI uhI : DInterval}
    {p pl_lo_r q_lo_r hi_r lam α ul uh : ℝ}
    (hplLo_m : plLo.mem pl_lo_r) (hp_ge : pl_lo_r ≤ p)
    (hqLo_m : qLo.mem q_lo_r) (hq_ge : q_lo_r ≤ 1 - p)
    (hhiI : hiI.mem hi_r) (hlam_hi : lam ≤ hi_r) (hlam_nn : 0 ≤ lam)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (ho0_m : o0.mem o0.lo.toReal) (ho0_pos : 0 < o0.lo.toReal)
    (ha1_m : a1.mem a1.lo.toReal) (ha1_nn : 0 ≤ a1.lo.toReal)
    (hul : ulI.mem ul) (huh : uhI.mem uh)
    (hLo0 : ∀ᵐ x ∂Mixture.negativeSignNoise P, -o0.lo.toReal ≤ x)
    (hLo1 : ∀ᵐ x ∂Mixture.positiveSignNoise P, -a1.lo.toReal ≤ x)
    (hs0_eq : (1 - p) * (∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P) = (1 - α) * (lam / 5))
    (hs1_eq : p * (∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P) = α * (lam / 5)) :
    ∀ {zs : List Nat} {prods : List IncMgfProd},
      buildIncProductsDI hiI qLo plLo o0 a1 ulI uhI zs = some prods →
      ∀ pr ∈ prods,
        0 ≤ pr.r0.toReal ∧ 0 ≤ pr.r1.toReal ∧
        Real.exp ((pr.z : ℝ) * ul) ≤ pr.fl.toReal ∧
        Real.exp ((pr.z : ℝ) * uh) ≤ pr.fh.toReal ∧
        (∀ j ≤ 5, ∀ d : ℝ,
          (Mixture.pairedNoiseLaw (Mixture.negativeSignNoise P) (Mixture.positiveSignNoise P) 5).real
            {ω | commonNoiseSum 5 j (fun i => (ω i).1) (fun i => (ω i).2) ≤ -d} ≤
          Real.exp (-(pr.z : ℝ) * d) *
            ((1 + pr.r0.toReal * (1 - α)) ^ (5 - j) * (1 + pr.r1.toReal * α) ^ j)) := by
  have hi_nn : 0 ≤ hi_r := hlam_nn.trans hlam_hi
  intro zs
  induction zs with
  | nil =>
    intro prods h pr hpr
    simp [buildIncProductsDI] at h; subst h; simp at hpr
  | cons z zs ih =>
    intro prods h pr hpr
    unfold buildIncProductsDI at h
    cases hrest : buildIncProductsDI hiI qLo plLo o0 a1 ulI uhI zs with
    | none => rw [hrest] at h; simp at h
    | some rest =>
      rw [hrest] at h; dsimp only at h
      by_cases hcap : SInt.ble (DInterval.ofNat 50).lo
          (SInt.max (DInterval.mulNat z o0).hi (DInterval.mulNat z a1).hi) = true
      · simp only [hcap, ite_true, Option.some.injEq] at h; subst h
        exact ih hrest pr hpr
      · simp only [hcap, Bool.false_eq_true, ite_false] at h
        set den0 := DInterval.mul (DInterval.mulNat 5 qLo) (DInterval.sq o0)
        cases hd0p : den0.posGuard with
        | false => rw [hd0p] at h; simp at h
        | true =>
          rw [hd0p] at h; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
          set zO0 := DInterval.mulNat z o0
          set za1 := DInterval.mulNat z a1
          cases hez0 : expPos64Checked zO0 with
          | none => rw [hez0] at h; simp at h
          | some ez0 =>
            rw [hez0] at h
            cases hfl : expHiChecked (DInterval.mulNat z ulI) with
            | none => rw [hfl] at h; simp at h
            | some fl =>
              rw [hfl] at h
              cases hfh : expHiChecked (DInterval.mulNat z uhI) with
              | none => rw [hfh] at h; simp at h
              | some fh =>
                rw [hfh] at h; dsimp only at h
                have hzO0_m := DInterval.mem_mulNat z ho0_m
                have hez0_m := mem_expPos64Checked hez0 hzO0_m
                have hfl_le := expHiChecked_sound hfl (DInterval.mem_mulNat z hul)
                have hfh_le := expHiChecked_sound hfh (DInterval.mem_mulNat z huh)
                have hden0_m : den0.mem (5 * q_lo_r * o0.lo.toReal ^ 2) := by
                  have hm := DInterval.mem_mul (DInterval.mem_mulNat 5 hqLo_m) (DInterval.mem_sq ho0_m)
                  simpa [mul_assoc] using hm
                have hq_pos : 0 < q_lo_r := by
                  have hd_pos := DInterval.pos_of_posGuard hd0p hden0_m
                  nlinarith [sq_pos_of_pos ho0_pos]
                have h1p_pos : 0 < 1 - p := hq_pos.trans_le hq_ge
                have hs0_le : (∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P) ≤
                    hi_r / (5 * q_lo_r) * (1 - α) := by
                  have hs0_id : (∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P) =
                      lam / (5 * (1 - p)) * (1 - α) := by
                    have hmul : (1 - p) * (lam / (5 * (1 - p)) * (1 - α)) = (1 - α) * (lam / 5) := by
                      field_simp [h1p_pos.ne']
                    exact mul_left_cancel₀ h1p_pos.ne' (hs0_eq.trans hmul.symm)
                  rw [hs0_id]
                  refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr hα1)
                  exact (div_le_div_of_nonneg_right hlam_hi (by positivity)).trans
                    (div_le_div_of_nonneg_left hi_nn (by positivity) (by linarith))
                set r0_real := hi_r / (5 * q_lo_r * o0.lo.toReal ^ 2) *
                  (Real.exp ((z : ℝ) * o0.lo.toReal) - 1 - (z : ℝ) * o0.lo.toReal)
                have hexp_rem0_nn : 0 ≤ Real.exp ((z : ℝ) * o0.lo.toReal) - 1 - (z : ℝ) * o0.lo.toReal := by
                  rw [exp_sub_one_sub_eq_sq_mul_expQuadRemainder]
                  exact mul_nonneg (sq_nonneg _) (expQuadRemainder_nonneg _)
                have hr0_real_nn : 0 ≤ r0_real := by dsimp [r0_real]; positivity
                set r0S := (DInterval.mul (DInterval.divPos hiI den0)
                  (DInterval.sub (DInterval.sub ez0 (DInterval.ofNat 1)) zO0)).hi
                have hr0_le : r0_real ≤ r0S.toReal := by
                  have hm := DInterval.mem_mul (DInterval.mem_divPos hd0p hhiI hden0_m)
                    (DInterval.mem_sub (DInterval.mem_sub hez0_m (DInterval.mem_ofNat 1)) hzO0_m)
                  simpa [r0_real, r0S] using hm.2
                have hm0_le : oneSidedMgfM o0.lo.toReal (z : ℝ) (hi_r / (5 * q_lo_r) * (1 - α)) ≤
                    1 + r0S.toReal * (1 - α) := by
                  have hw0_nn : 0 ≤ hi_r / (5 * q_lo_r) * (1 - α) :=
                    mul_nonneg (div_nonneg hi_nn (by positivity)) (sub_nonneg.mpr hα1)
                  have hb := oneSidedMgfM_le_bennett (w := hi_r / (5 * q_lo_r) * (1 - α))
                    ho0_pos (Nat.cast_nonneg z) hw0_nn
                  have hid : (hi_r / (5 * q_lo_r) * (1 - α)) / o0.lo.toReal ^ 2 *
                      (Real.exp ((z : ℝ) * o0.lo.toReal) - 1 - (z : ℝ) * o0.lo.toReal) =
                      r0_real * (1 - α) := by dsimp [r0_real]; ring
                  rw [hid] at hb
                  linarith [mul_le_mul_of_nonneg_right hr0_le (sub_nonneg.mpr hα1)]
                cases ha1p : a1.posGuard with
                | true =>
                  rw [ha1p] at h; simp only [↓reduceIte] at h
                  set den1 := DInterval.mul (DInterval.mulNat 5 plLo) (DInterval.sq a1)
                  cases hd1p : den1.posGuard with
                  | false => rw [hd1p] at h; simp at h
                  | true =>
                    rw [hd1p] at h; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
                    cases hez1 : expPos64Checked za1 with
                    | none => rw [hez1] at h; simp at h
                    | some ez1 =>
                      rw [hez1] at h; injection h with h'; subst h'
                      rcases List.mem_cons.mp hpr with rfl | hmem_rest
                      · have ha1_pos : 0 < a1.lo.toReal := (DInterval.posGuard_iff a1).mp ha1p
                        have hza1_m := DInterval.mem_mulNat z ha1_m
                        have hez1_m := mem_expPos64Checked hez1 hza1_m
                        have hden1_m : den1.mem (5 * pl_lo_r * a1.lo.toReal ^ 2) := by
                          have hm := DInterval.mem_mul (DInterval.mem_mulNat 5 hplLo_m) (DInterval.mem_sq ha1_m)
                          simpa [mul_assoc] using hm
                        have hp_lo : 0 < pl_lo_r := by
                          have hd_pos := DInterval.pos_of_posGuard hd1p hden1_m
                          nlinarith [sq_pos_of_pos ha1_pos]
                        have hp_pos : 0 < p := hp_lo.trans_le hp_ge
                        have hs1_le : (∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P) ≤
                            hi_r / (5 * pl_lo_r) * α := by
                          have hs1_id : (∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P) =
                              lam / (5 * p) * α := by
                            have hmul : p * (lam / (5 * p) * α) = α * (lam / 5) := by
                              field_simp [hp_pos.ne']
                            exact mul_left_cancel₀ hp_pos.ne' (hs1_eq.trans hmul.symm)
                          rw [hs1_id]
                          refine mul_le_mul_of_nonneg_right ?_ hα0
                          exact (div_le_div_of_nonneg_right hlam_hi (by positivity)).trans
                            (div_le_div_of_nonneg_left hi_nn (by positivity) (by linarith))
                        set r1_real := hi_r / (5 * pl_lo_r * a1.lo.toReal ^ 2) *
                          (Real.exp ((z : ℝ) * a1.lo.toReal) - 1 - (z : ℝ) * a1.lo.toReal)
                        have hexp_rem1_nn :
                            0 ≤ Real.exp ((z : ℝ) * a1.lo.toReal) - 1 - (z : ℝ) * a1.lo.toReal := by
                          rw [exp_sub_one_sub_eq_sq_mul_expQuadRemainder]
                          exact mul_nonneg (sq_nonneg _) (expQuadRemainder_nonneg _)
                        have hr1_real_nn : 0 ≤ r1_real := by dsimp [r1_real]; positivity
                        set r1S := (DInterval.mul (DInterval.divPos hiI den1)
                          (DInterval.sub (DInterval.sub ez1 (DInterval.ofNat 1)) za1)).hi
                        have hr1_le : r1_real ≤ r1S.toReal := by
                          have hm := DInterval.mem_mul (DInterval.mem_divPos hd1p hhiI hden1_m)
                            (DInterval.mem_sub (DInterval.mem_sub hez1_m (DInterval.mem_ofNat 1)) hza1_m)
                          simpa [r1_real, r1S] using hm.2
                        have hm1_le : oneSidedMgfM a1.lo.toReal (z : ℝ) (hi_r / (5 * pl_lo_r) * α) ≤
                            1 + r1S.toReal * α := by
                          have hw1_nn : 0 ≤ hi_r / (5 * pl_lo_r) * α :=
                            mul_nonneg (div_nonneg hi_nn (by positivity)) hα0
                          have hb := oneSidedMgfM_le_bennett (w := hi_r / (5 * pl_lo_r) * α)
                            ha1_pos (Nat.cast_nonneg z) hw1_nn
                          have hid : (hi_r / (5 * pl_lo_r) * α) / a1.lo.toReal ^ 2 *
                              (Real.exp ((z : ℝ) * a1.lo.toReal) - 1 - (z : ℝ) * a1.lo.toReal) =
                              r1_real * α := by dsimp [r1_real]; ring
                          rw [hid] at hb
                          linarith [mul_le_mul_of_nonneg_right hr1_le hα0]
                        refine ⟨hr0_real_nn.trans hr0_le, hr1_real_nn.trans hr1_le, hfl_le, hfh_le, ?_⟩
                        intro j hj d
                        have hch := prob_commonNoiseSum_le_chernoff_oneSidedMgfM (d := d)
                          (Mixture.negativeSignNoise P) (Mixture.positiveSignNoise P)
                          (Mixture.signNoises_integrable_sq hP).1 (Mixture.signNoises_integrable_sq hP).2
                          (Mixture.signNoises_centered hP).1 (Mixture.signNoises_centered hP).2
                          ho0_pos ha1_pos (Nat.cast_nonneg z) hLo0 hLo1 hs0_le hs1_le hj
                        dsimp only at hch
                        have hm0_nn : 0 ≤ oneSidedMgfM o0.lo.toReal (z : ℝ) (hi_r / (5 * q_lo_r) * (1 - α)) := by
                          unfold oneSidedMgfM
                          have : 0 ≤ hi_r / (5 * q_lo_r) * (1 - α) := mul_nonneg (by positivity) (sub_nonneg.mpr hα1)
                          positivity
                        have hm1_nn : 0 ≤ oneSidedMgfM a1.lo.toReal (z : ℝ) (hi_r / (5 * pl_lo_r) * α) := by
                          unfold oneSidedMgfM
                          have : 0 ≤ hi_r / (5 * pl_lo_r) * α := by positivity
                          positivity
                        have hprod_le :
                            (oneSidedMgfM o0.lo.toReal (z : ℝ) (hi_r / (5 * q_lo_r) * (1 - α))) ^ (5 - j) *
                              (oneSidedMgfM a1.lo.toReal (z : ℝ) (hi_r / (5 * pl_lo_r) * α)) ^ j ≤
                            (1 + r0S.toReal * (1 - α)) ^ (5 - j) * (1 + r1S.toReal * α) ^ j :=
                          mul_le_mul (pow_le_pow_left₀ hm0_nn hm0_le _) (pow_le_pow_left₀ hm1_nn hm1_le _)
                            (pow_nonneg hm1_nn _) (pow_nonneg (hm0_nn.trans hm0_le) _)
                        exact hch.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hprod_le (Real.exp_pos _).le)
                      · exact ih hrest pr hmem_rest
                | false =>
                  rw [ha1p] at h; simp only [Bool.false_eq_true, ite_false, Option.some.injEq] at h
                  subst h
                  rcases List.mem_cons.mp hpr with rfl | hmem_rest
                  · have ha1_zero : a1.lo.toReal = 0 := by
                      have hnot : ¬ (0 < a1.lo.toReal) := fun hp =>
                        Bool.false_ne_true (ha1p ▸ (DInterval.posGuard_iff a1).mpr hp)
                      linarith
                    have hs1_zero : (∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P) = 0 := by
                      have hnn_u : ∀ᵐ x ∂Mixture.positiveSignNoise P, 0 ≤ x := by
                        filter_upwards [hLo1] with x hx; linarith [ha1_zero]
                      have hz_u := (integral_eq_zero_iff_of_nonneg_ae hnn_u
                        (Mixture.signNoises_integrable hP).2).mp (Mixture.signNoises_centered hP).2
                      have hz_sq : ∀ᵐ x ∂Mixture.positiveSignNoise P, x ^ 2 = 0 := by
                        filter_upwards [hz_u] with x hx; simp only [Pi.zero_apply] at hx; simp [hx]
                      rw [integral_congr_ae hz_sq, integral_zero]
                    refine ⟨hr0_real_nn.trans hr0_le, by simp [SInt.toReal_zero], hfl_le, hfh_le, ?_⟩
                    intro j hj d
                    have hLo1_one : ∀ᵐ x ∂Mixture.positiveSignNoise P, -(1 : ℝ) ≤ x := by
                      filter_upwards [hLo1] with x hx; linarith [ha1_zero]
                    have hch := prob_commonNoiseSum_le_chernoff_oneSidedMgfM (d := d)
                      (Mixture.negativeSignNoise P) (Mixture.positiveSignNoise P)
                      (Mixture.signNoises_integrable_sq hP).1 (Mixture.signNoises_integrable_sq hP).2
                      (Mixture.signNoises_centered hP).1 (Mixture.signNoises_centered hP).2
                      ho0_pos zero_lt_one (Nat.cast_nonneg z) hLo0 hLo1_one hs0_le
                      (by rw [hs1_zero] : (∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P) ≤ 0) hj
                    dsimp only at hch
                    have hm1_eq : oneSidedMgfM 1 (z : ℝ) 0 = 1 := by unfold oneSidedMgfM; simp
                    rw [hm1_eq, one_pow, mul_one] at hch
                    have hm0_nn : 0 ≤ oneSidedMgfM o0.lo.toReal (z : ℝ) (hi_r / (5 * q_lo_r) * (1 - α)) := by
                      unfold oneSidedMgfM
                      have : 0 ≤ hi_r / (5 * q_lo_r) * (1 - α) := mul_nonneg (by positivity) (sub_nonneg.mpr hα1)
                      positivity
                    have hprod_le :
                        (oneSidedMgfM o0.lo.toReal (z : ℝ) (hi_r / (5 * q_lo_r) * (1 - α))) ^ (5 - j) ≤
                          (1 + r0S.toReal * (1 - α)) ^ (5 - j) * (1 + SInt.zero.toReal * α) ^ j := by
                      simp only [SInt.toReal_zero, zero_mul, add_zero, one_pow, mul_one]
                      exact pow_le_pow_left₀ hm0_nn hm0_le _
                    exact hch.trans (mul_le_mul_of_nonneg_left hprod_le (Real.exp_pos _).le)
                  · exact ih hrest pr hmem_rest

private theorem evalIncMgfCands_sound {j k : Nat} (hkj : k < j) (hj5 : j ≤ 5)
    {alI ahI : DInterval} {al ah α ul uh u Pj : ℝ}
    (halI : alI.mem al) (hahI : ahI.mem ah) (hal0 : 0 ≤ al) (hah1 : ah ≤ 1)
    (hα : α ∈ Icc al ah) (hu : u ∈ Icc ul uh)
    {curRight curVal curLip : SInt}
    (hR0 : Pj ≤ curRight.toReal)
    (hL0 : Pj ≤ curVal.toReal + curLip.toReal * (u - ul)) :
    ∀ {prods : List IncMgfProd} {bestR bestL bestLip : SInt},
      (∀ pr ∈ prods,
        0 ≤ pr.r0.toReal ∧ 0 ≤ pr.r1.toReal ∧
        Real.exp ((pr.z : ℝ) * ul) ≤ pr.fl.toReal ∧
        Real.exp ((pr.z : ℝ) * uh) ≤ pr.fh.toReal ∧
        Pj ≤ Real.exp (-(pr.z : ℝ) * (((j : ℝ) - (k : ℝ)) - u)) *
          ((1 + pr.r0.toReal * (1 - α)) ^ (5 - j) * (1 + pr.r1.toReal * α) ^ j)) →
      evalIncMgfCands j k alI ahI curRight curVal curLip prods = some (bestR, bestL, bestLip) →
      Pj ≤ bestR.toReal ∧ Pj ≤ bestL.toReal + bestLip.toReal * (u - ul) := by
  intro prods
  induction prods generalizing curRight curVal curLip with
  | nil =>
    intro bestR bestL bestLip _ h
    unfold evalIncMgfCands at h; injection h with h'
    rcases Prod.mk.inj h' with ⟨rfl, h2⟩
    rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
    exact ⟨hR0, hL0⟩
  | cons pr prs ih =>
    intro bestR bestL bestLip hprs h
    unfold evalIncMgfCands at h
    set mgfHi := maxMgfHiDI j pr.r0 pr.r1 alI ahI
    cases heNeg : expNeg64Checked (DInterval.ofNat (Nat.mul pr.z (Nat.sub j k))) with
    | none => rw [heNeg] at h; simp at h
    | some eNeg =>
      rw [heNeg] at h; dsimp only at h
      obtain ⟨hr0_nn, hr1_nn, hfl_le, hfh_le, hPj_mgf⟩ := hprs pr List.mem_cons_self
      have hmgf_le := maxMgfHiDI_sound hj5 halI hahI hal0 hah1 hα hr0_nn hr1_nn
      have heNeg_m := mem_expNeg64Checked heNeg (DInterval.mem_ofNat (pr.z * (j - k)))
      have hjk_cast : ((pr.z * (j - k) : ℕ) : ℝ) = (pr.z : ℝ) * ((j : ℝ) - (k : ℝ)) := by
        rw [Nat.cast_mul, Nat.cast_sub hkj.le]
      rw [hjk_cast] at heNeg_m
      set cHi := (DInterval.mul ⟨mgfHi, mgfHi⟩ ⟨eNeg.hi, eNeg.hi⟩).hi
      have hcHi_m := DInterval.mem_mul (pt_mem mgfHi) (pt_mem eNeg.hi)
      have hmgf_nn : 0 ≤ (1 + pr.r0.toReal * (1 - α)) ^ (5 - j) * (1 + pr.r1.toReal * α) ^ j := by
        have hα0 : 0 ≤ α := hal0.trans hα.1
        have hα1 : α ≤ 1 := hα.2.trans hah1
        positivity
      have hcHi_ge :
          ((1 + pr.r0.toReal * (1 - α)) ^ (5 - j) * (1 + pr.r1.toReal * α) ^ j) *
            Real.exp (-((pr.z : ℝ) * ((j : ℝ) - (k : ℝ)))) ≤ cHi.toReal := by
        have hm := mul_le_mul hmgf_le heNeg_m.2 (Real.exp_pos _).le (hmgf_nn.trans hmgf_le)
        exact hm.trans hcHi_m.2
      have hcHi_nn : 0 ≤ cHi.toReal :=
        (mul_nonneg hmgf_nn (Real.exp_pos _).le).trans hcHi_ge
      have hPj_C : Pj ≤ cHi.toReal * Real.exp ((pr.z : ℝ) * u) := by
        have hid : Real.exp (-(pr.z : ℝ) * (((j : ℝ) - (k : ℝ)) - u)) =
            Real.exp (-((pr.z : ℝ) * ((j : ℝ) - (k : ℝ)))) * Real.exp ((pr.z : ℝ) * u) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [hid] at hPj_mgf
        calc
          Pj ≤ (((1 + pr.r0.toReal * (1 - α)) ^ (5 - j) * (1 + pr.r1.toReal * α) ^ j) *
                Real.exp (-((pr.z : ℝ) * ((j : ℝ) - (k : ℝ))))) * Real.exp ((pr.z : ℝ) * u) := by
              linarith [hPj_mgf]
          _ ≤ cHi.toReal * Real.exp ((pr.z : ℝ) * u) :=
              mul_le_mul_of_nonneg_right hcHi_ge (Real.exp_pos _).le
      set rCand := (DInterval.mul ⟨cHi, cHi⟩ ⟨pr.fh, pr.fh⟩).hi
      set lVal := (DInterval.mul ⟨cHi, cHi⟩ ⟨pr.fl, pr.fl⟩).hi
      set lLip := (DInterval.mul (DInterval.mulNat pr.z ⟨cHi, cHi⟩) ⟨pr.fh, pr.fh⟩).hi
      have hrCand_ge : Pj ≤ rCand.toReal := by
        have hexp_uh : Real.exp ((pr.z : ℝ) * u) ≤ Real.exp ((pr.z : ℝ) * uh) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu.2 (Nat.cast_nonneg pr.z))
        have hm := DInterval.mem_mul (⟨le_rfl, le_rfl⟩ : (⟨cHi, cHi⟩ : DInterval).mem cHi.toReal)
          (⟨le_rfl, le_rfl⟩ : (⟨pr.fh, pr.fh⟩ : DInterval).mem pr.fh.toReal)
        exact hPj_C.trans ((mul_le_mul_of_nonneg_left (hexp_uh.trans hfh_le) hcHi_nn).trans hm.2)
      have hlAff_ge : Pj ≤ lVal.toReal + lLip.toReal * (u - ul) := by
        let gz : ℝ → ℝ := fun x => cHi.toReal * Real.exp ((pr.z : ℝ) * x) - lLip.toReal * x
        let gz' : ℝ → ℝ := fun x => cHi.toReal * ((pr.z : ℝ) * Real.exp ((pr.z : ℝ) * x)) - lLip.toReal
        have hm_lip := DInterval.mem_mul
          (DInterval.mem_mulNat pr.z (pt_mem cHi))
          (pt_mem pr.fh)
        have hanti : AntitoneOn gz (Icc ul u) := by
          refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := gz') (convex_Icc ul u) ?_ ?_ ?_
          · intro x _; dsimp [gz]; fun_prop
          · intro x _
            have hd_lin : HasDerivAt (fun y : ℝ => (pr.z : ℝ) * y) (pr.z : ℝ) x := by
              simpa using (hasDerivAt_id x).const_mul (pr.z : ℝ)
            have hd_e : HasDerivAt (fun y : ℝ => Real.exp ((pr.z : ℝ) * y))
                ((pr.z : ℝ) * Real.exp ((pr.z : ℝ) * x)) x :=
              ((Real.hasDerivAt_exp ((pr.z : ℝ) * x)).comp x hd_lin).congr_deriv (by ring)
            have hdlip : HasDerivAt (fun y : ℝ => lLip.toReal * y) lLip.toReal x := by
              simpa using (hasDerivAt_id x).const_mul lLip.toReal
            exact ((hd_e.const_mul cHi.toReal).sub hdlip).hasDerivWithinAt
          · intro x hx
            have hxi := interior_subset hx
            have hexp_x : Real.exp ((pr.z : ℝ) * x) ≤ pr.fh.toReal :=
              (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hxi.2.trans hu.2) (Nat.cast_nonneg pr.z))).trans hfh_le
            have hprod : cHi.toReal * ((pr.z : ℝ) * Real.exp ((pr.z : ℝ) * x)) ≤ lLip.toReal := by
              have h1 : ((pr.z : ℝ) * cHi.toReal) * Real.exp ((pr.z : ℝ) * x) ≤
                  ((pr.z : ℝ) * cHi.toReal) * pr.fh.toReal :=
                mul_le_mul_of_nonneg_left hexp_x (mul_nonneg (Nat.cast_nonneg pr.z) hcHi_nn)
              linarith [hm_lip.2, show cHi.toReal * ((pr.z : ℝ) * Real.exp ((pr.z : ℝ) * x)) =
                ((pr.z : ℝ) * cHi.toReal) * Real.exp ((pr.z : ℝ) * x) by ring]
            dsimp [gz']; linarith
        have hgu := hanti ⟨le_rfl, hu.1⟩ ⟨hu.1, le_rfl⟩ hu.1
        dsimp [gz] at hgu
        have hm_val := DInterval.mem_mul (pt_mem cHi) (pt_mem pr.fl)
        have hval_ge : cHi.toReal * Real.exp ((pr.z : ℝ) * ul) ≤ lVal.toReal :=
          (mul_le_mul_of_nonneg_left hfl_le hcHi_nn).trans hm_val.2
        linarith [hPj_C, hgu, hval_ge]
      have hnextR : Pj ≤ (SInt.min curRight rCand).toReal := by
        rw [SInt.toReal_min]; exact le_min hR0 hrCand_ge
      split_ifs at h with hlt
      · exact ih hnextR hlAff_ge (fun p hp => hprs p (List.mem_cons_of_mem _ hp)) h
      · exact ih hnextR hL0 (fun p hp => hprs p (List.mem_cons_of_mem _ hp)) h

private theorem cantelli_deriv_le_of_v_le_three_sq {v a d : ℝ}
    (hv : 0 ≤ v) (ha : 0 < a) (had : a ≤ d) (hv3 : v ≤ 3 * a ^ 2) :
    2 * v * d / (v + d ^ 2) ^ 2 ≤ 2 * v * a / (v + a ^ 2) ^ 2 := by
  have hd_pos : 0 < d := ha.trans_le had
  have hden_d : 0 < (v + d ^ 2) ^ 2 := by positivity
  have hden_a : 0 < (v + a ^ 2) ^ 2 := by positivity
  rw [div_le_div_iff₀ hden_d hden_a]
  have hid : a * (v + d ^ 2) ^ 2 - d * (v + a ^ 2) ^ 2 =
      (d - a) * ((3 * a ^ 2 - v) * (a ^ 2 + v) +
        (d * a * (d ^ 2 + d * a + a ^ 2 + 2 * v) - a ^ 2 * (3 * a ^ 2 + 2 * v))) := by ring
  have hp1 : 0 ≤ (3 * a ^ 2 - v) * (a ^ 2 + v) := mul_nonneg (by linarith) (by positivity)
  have hp2 : a ^ 2 * (3 * a ^ 2 + 2 * v) ≤ d * a * (d ^ 2 + d * a + a ^ 2 + 2 * v) := by
    have hda : a ^ 2 ≤ d * a := by nlinarith
    have hsum : 3 * a ^ 2 + 2 * v ≤ d ^ 2 + d * a + a ^ 2 + 2 * v := by nlinarith
    exact mul_le_mul hda hsum (by positivity) (by positivity)
  have hdiff : 0 ≤ a * (v + d ^ 2) ^ 2 - d * (v + a ^ 2) ^ 2 := by
    rw [hid]; exact mul_nonneg (sub_nonneg.mpr had) (by linarith)
  nlinarith [mul_nonneg (show 0 ≤ 2 * v by positivity) hdiff]

private theorem cantelli_deriv_le_of_three_sq_le_v {v d b : ℝ}
    (hd : 0 < d) (hdb : d ≤ b) (hv3 : 3 * b ^ 2 ≤ v) :
    2 * v * d / (v + d ^ 2) ^ 2 ≤ 2 * v * b / (v + b ^ 2) ^ 2 := by
  have hb_pos : 0 < b := hd.trans_le hdb
  have hv : 0 ≤ v := by nlinarith [sq_nonneg b]
  have hden_d : 0 < (v + d ^ 2) ^ 2 := by positivity
  have hden_b : 0 < (v + b ^ 2) ^ 2 := by positivity
  rw [div_le_div_iff₀ hden_d hden_b]
  have hid : b * (v + d ^ 2) ^ 2 - d * (v + b ^ 2) ^ 2 =
      (b - d) * ((v - 3 * b ^ 2) * (v + b ^ 2) +
        (b ^ 2 * (3 * b ^ 2 + 2 * v) - d * b * (d ^ 2 + d * b + b ^ 2 + 2 * v))) := by ring
  have hp1 : 0 ≤ (v - 3 * b ^ 2) * (v + b ^ 2) := mul_nonneg (by linarith) (by positivity)
  have hp2 : d * b * (d ^ 2 + d * b + b ^ 2 + 2 * v) ≤ b ^ 2 * (3 * b ^ 2 + 2 * v) := by
    have hdb2 : d * b ≤ b ^ 2 := by nlinarith
    have hsum : d ^ 2 + d * b + b ^ 2 + 2 * v ≤ 3 * b ^ 2 + 2 * v := by nlinarith
    exact mul_le_mul hdb2 hsum (by positivity) (by positivity)
  have hdiff : 0 ≤ b * (v + d ^ 2) ^ 2 - d * (v + b ^ 2) ^ 2 := by
    rw [hid]; exact mul_nonneg (sub_nonneg.mpr hdb) (by linarith)
  nlinarith [mul_nonneg (show 0 ≤ 2 * v by positivity) hdiff]

private theorem cantelli_deriv_le_amgm_peak {v d : ℝ} (hv : 0 < v) (hd : 0 < d) :
    2 * v * d / (v + d ^ 2) ^ 2 ≤ (9 / 8 : ℝ) / Real.sqrt (3 * v) := by
  set r := Real.sqrt (3 * v)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hr_sq : r ^ 2 = 3 * v := Real.sq_sqrt (by positivity)
  have hv_eq : v = r ^ 2 / 3 := by linarith
  have hden : 0 < (v + d ^ 2) ^ 2 := by positivity
  rw [div_le_div_iff₀ hden hr_pos]
  have hid : (9 / 8 : ℝ) * (v + d ^ 2) ^ 2 - 2 * v * d * r =
      (1 / 24 : ℝ) * (r - 3 * d) ^ 2 * (3 * r ^ 2 + 2 * r * d + 3 * d ^ 2) := by
    rw [hv_eq]; ring
  have hnn : 0 ≤ (1 / 24 : ℝ) * (r - 3 * d) ^ 2 * (3 * r ^ 2 + 2 * r * d + 3 * d ^ 2) :=
    mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (by positivity)
  linarith

private theorem incomingLoopDI_sound {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {k : Nat} {pl pu : URat}
    {pI lamI alI ahI alphaI ulI uhI s0I s1I nV : DInterval}
    {prods : List IncMgfProd}
    {al ah α ul uh u : ℝ}
    (hpl_v : pl.valid = true) (hpu_v : pu.valid = true) (hpu_le1 : pu.toReal ≤ 1)
    (hp_box : (P (Ioi (0 : ℝ)) : ℝ) ∈ Icc pl.toReal pu.toReal)
    (hpI : pI.mem (P (Ioi (0 : ℝ)) : ℝ))
    (hlamI : lamI.mem (5 * Mixture.signNoiseBudget P))
    (halI : alI.mem al) (hahI : ahI.mem ah) (hal0 : 0 ≤ al) (hah1 : ah ≤ 1)
    (hα_box : α ∈ Icc al ah) (halphaI : alphaI.mem α)
    (hulI : ulI.mem ul) (huhI : uhI.mem uh) (hu : u ∈ Icc ul uh)
    (hs0I : s0I.mem (∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P))
    (hs1I : s1I.mem (∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P))
    (hs0_eq : (1 - (P (Ioi (0 : ℝ)) : ℝ)) * (∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P) =
      (1 - α) * Mixture.signNoiseBudget P)
    (hs1_eq : (P (Ioi (0 : ℝ)) : ℝ) * (∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P) =
      α * Mixture.signNoiseBudget P)
    (hnV_m : nV.mem (5 * ((P (Ioi (0 : ℝ)) : ℝ) * (1 - (P (Ioi (0 : ℝ)) : ℝ)))))
    (hnV_pg : nV.posGuard = true)
    (hprs : ∀ pr ∈ prods,
      0 ≤ pr.r0.toReal ∧ 0 ≤ pr.r1.toReal ∧
      Real.exp ((pr.z : ℝ) * ul) ≤ pr.fl.toReal ∧
      Real.exp ((pr.z : ℝ) * uh) ≤ pr.fh.toReal ∧
      (∀ j ≤ 5, ∀ d : ℝ,
        (Mixture.pairedNoiseLaw (Mixture.negativeSignNoise P) (Mixture.positiveSignNoise P) 5).real
          {ω | commonNoiseSum 5 j (fun i => (ω i).1) (fun i => (ω i).2) ≤ -d} ≤
        Real.exp (-(pr.z : ℝ) * d) *
          ((1 + pr.r0.toReal * (1 - α)) ^ (5 - j) * (1 + pr.r1.toReal * α) ^ j))) :
    ∀ (rem j : Nat) {accR accL accLip : SInt},
      (0 < rem → k < j) → j + rem ≤ 6 →
      incomingLoopDI k pl pu pI lamI alI ahI alphaI ulI uhI s0I s1I nV prods rem j =
        some (accR, accL, accLip) →
      let p := (P (Ioi (0 : ℝ)) : ℝ)
      let μ_pair := Mixture.pairedNoiseLaw (Mixture.negativeSignNoise P) (Mixture.positiveSignNoise P) 5
      let sumSub := ∑ idx ∈ Finset.Ico j (j + rem),
        signBinomWeight 5 p idx *
          μ_pair.real {ω | commonNoiseSum 5 idx (fun i => (ω i).1) (fun i => (ω i).2) ≤
            u - ((idx : ℝ) - (k : ℝ))}
      sumSub ≤ accR.toReal ∧ sumSub ≤ accL.toReal + accLip.toReal * (u - ul) := by
  set p := (P (Ioi (0 : ℝ)) : ℝ)
  set s := Mixture.signNoiseBudget P
  set lam := 5 * s
  set s0 := ∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P
  set s1 := ∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P
  set μ_pair := Mixture.pairedNoiseLaw (Mixture.negativeSignNoise P) (Mixture.positiveSignNoise P) 5
  have hs0_nn : 0 ≤ s0 := integral_nonneg fun _ => sq_nonneg _
  have hs1_nn : 0 ≤ s1 := integral_nonneg fun _ => sq_nonneg _
  have hnV_pos : 0 < 5 * (p * (1 - p)) := DInterval.pos_of_posGuard hnV_pg hnV_m
  intro rem
  induction rem with
  | zero =>
    intro j accR accL accLip _ _ h
    unfold incomingLoopDI at h; injection h with h'
    rcases Prod.mk.inj h' with ⟨rfl, h2⟩
    rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
    simp [SInt.toReal_zero]
  | succ rem ih =>
    intro j accR accL accLip hkj_fn hjrem h
    have hkj : k < j := hkj_fn (Nat.succ_pos rem)
    have hj5 : j ≤ 5 := by omega
    unfold incomingLoopDI at h
    dsimp only at h
    set direct := DInterval.add (DInterval.mulNat (Nat.sub 5 j) s0I) (DInterval.mulNat j s1I)
    set coupled := DInterval.mul lamI
      (DInterval.add (DInterval.ofNat 1)
        (DInterval.divPos
          (DInterval.mul (DInterval.sub (DInterval.ofNat j) (DInterval.mulNat 5 pI))
            (DInterval.sub alphaI pI))
          nV))
    set vS := SInt.min direct.hi coupled.hi
    set dl := DInterval.sub (DInterval.ofNat (Nat.sub j k)) uhI
    set dh := DInterval.sub (DInterval.ofNat (Nat.sub j k)) ulI
    by_cases hg1 : (SInt.ble SInt.zero vS && dl.posGuard && dh.posGuard) = true
    · simp only [hg1, ↓reduceIte] at h
      simp only [Bool.and_eq_true] at hg1
      rcases hg1 with ⟨⟨hvS_b, hdl_pg⟩, hdh_pg⟩
      have hvS_nn : 0 ≤ vS.toReal := by
        have hb := (SInt.ble_iff_toReal_le SInt.zero vS).mp hvS_b; rwa [SInt.toReal_zero] at hb
      set vj_real : ℝ := (5 - j : ℕ) * s0 + (j : ℝ) * s1
      have hvj_dir : direct.mem vj_real := by
        change (DInterval.add (DInterval.mulNat (5 - j) s0I) (DInterval.mulNat j s1I)).mem vj_real
        simpa [vj_real] using DInterval.mem_add (DInterval.mem_mulNat (5 - j) hs0I)
          (DInterval.mem_mulNat j hs1I)
      have hvj_coup_eq : vj_real = lam * (1 + ((j : ℝ) - 5 * p) * (α - p) / (5 * (p * (1 - p)))) := by
        have hsub5 : ((5 - j : ℕ) : ℝ) = 5 - (j : ℝ) := Nat.cast_sub hj5
        have hmul : (5 * (p * (1 - p))) * (lam * (1 + ((j : ℝ) - 5 * p) * (α - p) / (5 * (p * (1 - p))))) =
            (5 * (p * (1 - p))) * vj_real := by
          have h1 : (5 * (p * (1 - p))) * (1 + ((j : ℝ) - 5 * p) * (α - p) / (5 * (p * (1 - p)))) =
              5 * (p * (1 - p)) + ((j : ℝ) - 5 * p) * (α - p) := by
            rw [mul_add, mul_one, mul_div_cancel₀ _ hnV_pos.ne']
          dsimp [vj_real, lam]
          calc
            (5 * (p * (1 - p))) * (5 * s * (1 + ((j : ℝ) - 5 * p) * (α - p) / (5 * (p * (1 - p)))))
              = 5 * s * ((5 * (p * (1 - p))) * (1 + ((j : ℝ) - 5 * p) * (α - p) / (5 * (p * (1 - p))))) := by ring
            _ = 5 * s * (5 * (p * (1 - p)) + ((j : ℝ) - 5 * p) * (α - p)) := by rw [h1]
            _ = 5 * p * (5 - (j : ℝ)) * ((1 - α) * s) + 5 * (1 - p) * (j : ℝ) * (α * s) := by ring
            _ = 5 * p * (5 - (j : ℝ)) * ((1 - p) * s0) + 5 * (1 - p) * (j : ℝ) * (p * s1) := by rw [← hs0_eq, ← hs1_eq]
            _ = (5 * (p * (1 - p))) * (((5 - j : ℕ) : ℝ) * s0 + (j : ℝ) * s1) := by rw [hsub5]; ring
        exact (mul_left_cancel₀ hnV_pos.ne' hmul).symm
      have hvj_coup : coupled.mem vj_real := by
        rw [hvj_coup_eq]
        have hm := DInterval.mem_mul hlamI
          (DInterval.mem_add (DInterval.mem_ofNat 1)
            (DInterval.mem_divPos hnV_pg
              (DInterval.mem_mul
                (DInterval.mem_sub (DInterval.mem_ofNat j) (DInterval.mem_mulNat 5 hpI))
                (DInterval.mem_sub halphaI hpI))
              hnV_m))
        simpa using hm
      have hvj_le : vj_real ≤ vS.toReal := by
        dsimp [vS]; rw [SInt.toReal_min]; exact le_min hvj_dir.2 hvj_coup.2
      set jk : ℝ := (j : ℝ) - (k : ℝ)
      have hjk_nat : ((j - k : ℕ) : ℝ) = jk := Nat.cast_sub hkj.le
      have hdl_m : dl.mem (jk - uh) := by
        change (DInterval.sub (DInterval.ofNat (j - k)) uhI).mem (jk - uh)
        rw [← hjk_nat]; exact DInterval.mem_sub (DInterval.mem_ofNat (j - k)) huhI
      have hdh_m : dh.mem (jk - ul) := by
        change (DInterval.sub (DInterval.ofNat (j - k)) ulI).mem (jk - ul)
        rw [← hjk_nat]; exact DInterval.mem_sub (DInterval.mem_ofNat (j - k)) hulI
      have hdl_lo_pos : 0 < dl.lo.toReal := (DInterval.posGuard_iff dl).mp hdl_pg
      have hdh_lo_pos : 0 < dh.lo.toReal := (DInterval.posGuard_iff dh).mp hdh_pg
      have hd_lo_pos : 0 < jk - uh := hdl_lo_pos.trans_le hdl_m.1
      have hd_hi_pos : 0 < jk - ul := hdh_lo_pos.trans_le hdh_m.1
      have hdu_pos : 0 < jk - u := by linarith [hu.2, hd_lo_pos]
      set vPt : DInterval := ⟨vS, vS⟩
      set dl2 := DInterval.sq dl
      set dh2 := DInterval.sq dh
      set denR := DInterval.add vPt dl2
      set denL := DInterval.add vPt dh2
      by_cases hg2 : (denR.posGuard && denL.posGuard) = true
      · simp only [hg2, ↓reduceIte] at h
        simp only [Bool.and_eq_true] at hg2
        rcases hg2 with ⟨hdenR_pg, hdenL_pg⟩
        have hvPt_m : vPt.mem vS.toReal := pt_mem vS
        have hdl2_m : dl2.mem ((jk - uh) ^ 2) := DInterval.mem_sq hdl_m
        have hdh2_m : dh2.mem ((jk - ul) ^ 2) := DInterval.mem_sq hdh_m
        have hdenR_m : denR.mem (vS.toReal + (jk - uh) ^ 2) := DInterval.mem_add hvPt_m hdl2_m
        have hdenL_m : denL.mem (vS.toReal + (jk - ul) ^ 2) := DInterval.mem_add hvPt_m hdh2_m
        set Pj : ℝ := μ_pair.real
          {ω | commonNoiseSum 5 j (fun i => (ω i).1) (fun i => (ω i).2) ≤ u - ((j : ℝ) - (k : ℝ))}
        have hPj_cant : Pj ≤ vS.toReal / (vS.toReal + (jk - u) ^ 2) := by
          have hc := prob_commonNoiseSum_le_cantelli
            (Mixture.negativeSignNoise P) (Mixture.positiveSignNoise P)
            (Mixture.signNoises_integrable_sq hP).1 (Mixture.signNoises_integrable_sq hP).2
            (Mixture.signNoises_centered hP).1 (Mixture.signNoises_centered hP).2
            hj5 hvS_nn hvj_le hdu_pos
          have hev : -(jk - u) = u - ((j : ℝ) - (k : ℝ)) := by dsimp [jk]; ring
          simpa only [hev] using hc
        set r0Cand := (DInterval.divPos vPt denR).hi
        set l0Val := (DInterval.divPos vPt denL).hi
        have hr0_ge : Pj ≤ r0Cand.toReal := by
          have hsq_le : (jk - uh) ^ 2 ≤ (jk - u) ^ 2 :=
            pow_le_pow_left₀ hd_lo_pos.le (by linarith [hu.2]) 2
          have hdiv_le : vS.toReal / (vS.toReal + (jk - u) ^ 2) ≤
              vS.toReal / (vS.toReal + (jk - uh) ^ 2) :=
            div_le_div_of_nonneg_left hvS_nn (by positivity) (by linarith)
          exact hPj_cant.trans (hdiv_le.trans (DInterval.mem_divPos hdenR_pg hvPt_m hdenR_m).2)
        have hl0_m := DInterval.mem_divPos hdenL_pg hvPt_m hdenL_m
        split at h
        · cases h
        · rename_i lip0 hlip
          have hlip0_valid : ∀ d ∈ Icc (jk - uh) (jk - ul),
              2 * vS.toReal * d / (vS.toReal + d ^ 2) ^ 2 ≤ lip0.toReal := by
            by_cases hvz : Nat.beq vS.mag 0 = true
            · simp only [hvz, ↓reduceIte] at hlip; injection hlip with h'; subst h'
              intro d _
              have hm0 : vS.mag = 0 := Nat.eq_of_beq_eq_true hvz
              have hv0 : vS.toReal = 0 := by
                rcases vS with ⟨neg, mag⟩; dsimp at hm0; subst hm0
                simp [SInt.toReal, SInt.toInt]
              simp [hv0, SInt.toReal_zero]
            · simp only [hvz, Bool.false_eq_true, ↓reduceIte] at hlip
              have hv_pos : 0 < vS.toReal := by
                rcases eq_or_lt_of_le hvS_nn with hv_eq0 | hv_lt
                · exfalso; apply hvz
                  rcases vS with ⟨neg, mag⟩
                  unfold SInt.toReal SInt.toInt at hv_eq0
                  dsimp only at hv_eq0
                  have hG := prawitzGridScale_pos
                  have hint0 := (div_eq_zero_iff.mp hv_eq0.symm).resolve_right hG.ne'
                  have hint_z : (if neg = true then -(mag : ℤ) else (mag : ℤ)) = 0 := by
                    exact_mod_cast hint0
                  cases neg <;> simp at hint_z <;> simp [hint_z]
                · exact hv_lt
              by_cases hb1 : SInt.ble vS (DInterval.mulNat 3 dl2).lo = true
              · simp only [hb1, ↓reduceIte] at hlip
                set sqR := DInterval.sq denR
                cases hsqR : sqR.posGuard with
                | false => rw [hsqR] at hlip; simp at hlip
                | true =>
                  simp only [hsqR, ↓reduceIte] at hlip; injection hlip with h'; subst h'
                  intro d hd
                  have hv3 : vS.toReal ≤ 3 * (jk - uh) ^ 2 := by
                    have hle := (SInt.ble_iff_toReal_le _ _).mp hb1
                    have hm := (DInterval.mem_mulNat 3 hdl2_m).1
                    rw [Nat.cast_ofNat] at hm
                    linarith
                  have hstep := cantelli_deriv_le_of_v_le_three_sq hvS_nn hd_lo_pos hd.1 hv3
                  have hm := DInterval.mem_divPos hsqR
                    (DInterval.mem_mul (DInterval.mem_mulNat 2 hvPt_m) hdl_m)
                    (DInterval.mem_sq hdenR_m)
                  exact hstep.trans (by simpa [mul_assoc] using hm.2)
              · simp only [hb1, Bool.false_eq_true, ↓reduceIte] at hlip
                by_cases hb2 : SInt.ble (DInterval.mulNat 3 dh2).hi vS = true
                · simp only [hb2, ↓reduceIte] at hlip
                  set sqL := DInterval.sq denL
                  cases hsqL : sqL.posGuard with
                  | false => rw [hsqL] at hlip; simp at hlip
                  | true =>
                    simp only [hsqL, ↓reduceIte] at hlip; injection hlip with h'; subst h'
                    intro d hd
                    have hv3 : 3 * (jk - ul) ^ 2 ≤ vS.toReal := by
                      have hle := (SInt.ble_iff_toReal_le _ _).mp hb2
                      have hm := (DInterval.mem_mulNat 3 hdh2_m).2
                      rw [Nat.cast_ofNat] at hm
                      linarith
                    have hstep := cantelli_deriv_le_of_three_sq_le_v (hd_lo_pos.trans_le hd.1) hd.2 hv3
                    have hm := DInterval.mem_divPos hsqL
                      (DInterval.mem_mul (DInterval.mem_mulNat 2 hvPt_m) hdh_m)
                      (DInterval.mem_sq hdenL_m)
                    exact hstep.trans (by simpa [mul_assoc] using hm.2)
                · simp only [hb2, Bool.false_eq_true, ↓reduceIte] at hlip
                  cases hsr3 : DInterval.sqrtChecked (DInterval.mulNat 3 vPt) with
                  | none => rw [hsr3] at hlip; simp at hlip
                  | some sr3V =>
                    rw [hsr3] at hlip; dsimp only at hlip
                    cases hsrp : sr3V.posGuard with
                    | false => rw [hsrp] at hlip; simp at hlip
                    | true =>
                      simp only [hsrp, ↓reduceIte] at hlip; injection hlip with h'; subst h'
                      intro d hd
                      have hstep := cantelli_deriv_le_amgm_peak hv_pos (hd_lo_pos.trans_le hd.1)
                      have hsr_m := DInterval.mem_sqrtChecked hsr3 (DInterval.mem_mulNat 3 hvPt_m)
                      have h98_m : (DInterval.ofURat ⟨9, 8⟩).mem (9 / 8 : ℝ) := by
                        have hm := DInterval.mem_ofURat (q := ⟨9, 8⟩) (by decide)
                        simpa [URat.toReal] using hm
                      have hm := DInterval.mem_divPos hsrp h98_m hsr_m
                      exact hstep.trans (by simpa using hm.2)
          have hl0_aff : Pj ≤ l0Val.toReal + lip0.toReal * (u - ul) := by
            have hcant_lip := cantelli_u_sub_le_lip hvS_nn hd_hi_pos hd_lo_pos hu hlip0_valid
            linarith [hPj_cant, hl0_m.2, hcant_lip]
          cases hev : evalIncMgfCands j k alI ahI r0Cand l0Val lip0 prods with
          | none => rw [hev] at h; simp at h
          | some best =>
            rcases best with ⟨bestR, bestL, bestLip⟩
            rw [hev] at h
            cases hrec : incomingLoopDI k pl pu pI lamI alI ahI alphaI ulI uhI s0I s1I nV
                prods rem (Nat.add j 1) with
            | none => rw [hrec] at h; simp at h
            | some rest =>
              rcases rest with ⟨restR, restL, restLip⟩
              rw [hrec] at h; dsimp only at h
              injection h with h'
              rcases Prod.mk.inj h' with ⟨rfl, h2⟩
              rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
              have hprs_j : ∀ pr ∈ prods,
                  0 ≤ pr.r0.toReal ∧ 0 ≤ pr.r1.toReal ∧
                  Real.exp ((pr.z : ℝ) * ul) ≤ pr.fl.toReal ∧
                  Real.exp ((pr.z : ℝ) * uh) ≤ pr.fh.toReal ∧
                  Pj ≤ Real.exp (-(pr.z : ℝ) * (((j : ℝ) - (k : ℝ)) - u)) *
                    ((1 + pr.r0.toReal * (1 - α)) ^ (5 - j) * (1 + pr.r1.toReal * α) ^ j) := by
                intro pr hpr
                obtain ⟨h1, h2, h3, h4, h5⟩ := hprs pr hpr
                refine ⟨h1, h2, h3, h4, ?_⟩
                have hc := h5 j hj5 (((j : ℝ) - (k : ℝ)) - u)
                have hev_eq : -(((j : ℝ) - (k : ℝ)) - u) = u - ((j : ℝ) - (k : ℝ)) := by ring
                simpa only [hev_eq] using hc
              obtain ⟨hbestR, hbestL⟩ :=
                evalIncMgfCands_sound hkj hj5 halI hahI hal0 hah1 hα_box hu hr0_ge hl0_aff hprs_j hev
              obtain ⟨hrestR, hrestL⟩ :=
                ih (j + 1) (fun _ => by omega) (by omega) hrec
              have hbj := (binom5MassBoundsDI_sound hpl_v hpu_v hpu_le1 hp_box hj5).2
              set bjHi := (binom5MassBoundsDI pl pu j).2
              have hbw_nn : 0 ≤ signBinomWeight 5 p j :=
                signBinomWeight_nonneg (pl.toReal_nonneg.trans hp_box.1) (hp_box.2.trans hpu_le1) j
              have hPj_nn : 0 ≤ Pj := measureReal_nonneg
              have hbj_nn : 0 ≤ bjHi.toReal := hbw_nn.trans hbj
              have htermR : signBinomWeight 5 p j * Pj ≤
                  (DInterval.mul ⟨bjHi, bjHi⟩ ⟨bestR, bestR⟩).hi.toReal := by
                have hm := DInterval.mem_mul (pt_mem bjHi) (pt_mem bestR)
                exact (mul_le_mul hbj hbestR hPj_nn hbj_nn).trans hm.2
              have hm_bL := DInterval.mem_mul (pt_mem bjHi) (pt_mem bestL)
              have hm_bLip := DInterval.mem_mul (pt_mem bjHi) (pt_mem bestLip)
              have htermL : signBinomWeight 5 p j * Pj ≤
                  (DInterval.mul ⟨bjHi, bjHi⟩ ⟨bestL, bestL⟩).hi.toReal +
                    (DInterval.mul ⟨bjHi, bjHi⟩ ⟨bestLip, bestLip⟩).hi.toReal * (u - ul) := by
                calc
                  signBinomWeight 5 p j * Pj
                    ≤ bjHi.toReal * (bestL.toReal + bestLip.toReal * (u - ul)) :=
                      mul_le_mul hbj hbestL hPj_nn hbj_nn
                  _ = bjHi.toReal * bestL.toReal + (bjHi.toReal * bestLip.toReal) * (u - ul) := by ring
                  _ ≤ (DInterval.mul ⟨bjHi, bjHi⟩ ⟨bestL, bestL⟩).hi.toReal +
                        (DInterval.mul ⟨bjHi, bjHi⟩ ⟨bestLip, bestLip⟩).hi.toReal * (u - ul) :=
                      add_le_add hm_bL.2 (mul_le_mul_of_nonneg_right hm_bLip.2 (sub_nonneg.mpr hu.1))
              have hsplit_sum :
                  (∑ idx ∈ Finset.Ico j (j + (rem + 1)),
                    signBinomWeight 5 p idx *
                      μ_pair.real {ω | commonNoiseSum 5 idx (fun i => (ω i).1) (fun i => (ω i).2) ≤
                        u - ((idx : ℝ) - (k : ℝ))}) =
                  signBinomWeight 5 p j * Pj +
                    ∑ idx ∈ Finset.Ico (j + 1) (j + 1 + rem),
                      signBinomWeight 5 p idx *
                        μ_pair.real {ω | commonNoiseSum 5 idx (fun i => (ω i).1) (fun i => (ω i).2) ≤
                          u - ((idx : ℝ) - (k : ℝ))} := by
                have heq_end : j + (rem + 1) = j + 1 + rem := by omega
                rw [heq_end, Finset.sum_eq_sum_Ico_succ_bot (by omega : j < j + 1 + rem)]
              dsimp only
              rw [hsplit_sum, SInt.toReal_add, SInt.toReal_add, SInt.toReal_add, add_mul]
              exact ⟨by linarith, by linarith⟩
      · simp only [hg2, Bool.false_eq_true, ↓reduceIte] at h; cases h
    · simp only [hg1, Bool.false_eq_true, ↓reduceIte] at h; cases h

theorem incomingPerCount5DI_sound {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {k : Nat} (hk : k ≤ 5) {pl pu : URat}
    {plI puI pI loI hiI lamI alI ahI alphaI ulI uhI s0I s1I o0 a1 nVl nVh : DInterval}
    {incTot incL incLip gaussLip : SInt}
    {hi_r al ah α ul uh u nvl_r nvh_r : ℝ}
    (h : incomingPerCount5DI k pl pu plI puI pI loI hiI lamI alI ahI alphaI ulI uhI
          s0I s1I o0 a1 nVl nVh = some (incTot, incL, incLip, gaussLip))
    (hpl_v : pl.valid = true) (hpu_v : pu.valid = true) (hpu_lt1 : pu.toReal < 1)
    (hp_box : (P (Ioi (0 : ℝ)) : ℝ) ∈ Icc pl.toReal pu.toReal)
    (hplI : plI.mem pl.toReal) (hpuI : puI.mem pu.toReal)
    (hpI : pI.mem (P (Ioi (0 : ℝ)) : ℝ))
    (hlo_le : loI.lo.toReal ≤ 5 * Mixture.signNoiseBudget P)
    (hhiI : hiI.mem hi_r) (hhi_ge : 5 * Mixture.signNoiseBudget P ≤ hi_r)
    (hlamI : lamI.mem (5 * Mixture.signNoiseBudget P))
    (halI : alI.mem al) (hahI : ahI.mem ah) (hal0 : 0 ≤ al) (hah1 : ah ≤ 1)
    (hα_box : α ∈ Icc al ah) (halphaI : alphaI.mem α)
    (hulI : ulI.mem ul) (huhI : uhI.mem uh) (hu : u ∈ Icc ul uh)
    (hs0I : s0I.mem (∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P))
    (hs1I : s1I.mem (∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P))
    (ho0_m : o0.mem o0.lo.toReal) (ha1_m : a1.mem a1.lo.toReal)
    (hLo0 : ∀ᵐ x ∂Mixture.negativeSignNoise P, -o0.lo.toReal ≤ x)
    (hLo1 : ∀ᵐ x ∂Mixture.positiveSignNoise P, -a1.lo.toReal ≤ x)
    (hs0_eq : (1 - (P (Ioi (0 : ℝ)) : ℝ)) * (∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P) =
      (1 - α) * Mixture.signNoiseBudget P)
    (hs1_eq : (P (Ioi (0 : ℝ)) : ℝ) * (∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P) =
      α * Mixture.signNoiseBudget P)
    (hnVl_m : nVl.mem nvl_r)
    (hnVl : nvl_r ≤ 5 * ((P (Ioi (0 : ℝ)) : ℝ) * (1 - (P (Ioi (0 : ℝ)) : ℝ))))
    (hnVh_m : nVh.mem nvh_r)
    (hnVh : 5 * ((P (Ioi (0 : ℝ)) : ℝ) * (1 - (P (Ioi (0 : ℝ)) : ℝ))) ≤ nvh_r) :
    let p := (P (Ioi (0 : ℝ)) : ℝ)
    let sr := Real.sqrt (5 : ℝ) * signScaleH P
    let μ_pair := Mixture.pairedNoiseLaw (Mixture.negativeSignNoise P) (Mixture.positiveSignNoise P) 5
    let incSum := ∑ j ∈ Finset.Ico (k + 1) 6,
      signBinomWeight 5 p j *
        μ_pair.real {ω | commonNoiseSum 5 j (fun i => (ω i).1) (fun i => (ω i).2) ≤
          u - ((j : ℝ) - (k : ℝ))}
    incSum - gaussianCDF (((k : ℝ) + u - 5 * p) / sr) ≤
        incTot.toReal - gaussianCDF (((k : ℝ) + ul - 5 * p) / sr) ∧
      incSum - gaussianCDF (((k : ℝ) + u - 5 * p) / sr) ≤
        incL.toReal - gaussianCDF (((k : ℝ) + ul - 5 * p) / sr) +
          (incLip.toReal - gaussLip.toReal) * (u - ul) := by
  dsimp only
  set p := (P (Ioi (0 : ℝ)) : ℝ)
  set s := Mixture.signNoiseBudget P
  set lam := 5 * s
  set sr := Real.sqrt (5 : ℝ) * signScaleH P
  set μ_pair := Mixture.pairedNoiseLaw (Mixture.negativeSignNoise P) (Mixture.positiveSignNoise P) 5
  have hs_nn : 0 ≤ s := Mixture.signNoiseBudget_nonneg P
  have hlam_nn : 0 ≤ lam := by dsimp [lam]; positivity
  have hsr_pos : 0 < sr := mul_pos (Real.sqrt_pos.mpr (by norm_num)) (signScaleH_pos hP)
  have hsr_sq : sr ^ 2 = 5 * (p * (1 - p)) + lam := by
    dsimp [sr, lam]
    have hw : (P (Ioi (0 : ℝ))ᶜ : ℝ) + (P (Ioi (0 : ℝ)) : ℝ) = 1 := by
      exact_mod_cast Mixture.partition_masses_add P (Ioi 0) measurableSet_Ioi
    have hqc : (P (Ioi (0 : ℝ))ᶜ : ℝ) = 1 - p := by dsimp [p]; linarith
    rw [mul_pow, Real.sq_sqrt (by norm_num), signScaleH_sq_eq hP]
    unfold Mixture.signTotalVariance
    rw [hqc]; dsimp [p, s]; ring
  unfold incomingPerCount5DI at h
  set one := DInterval.ofNat 1
  set qLo := DInterval.sub one ⟨puI.hi, puI.hi⟩
  set plLo : DInterval := ⟨plI.lo, plI.lo⟩
  set nV : DInterval := ⟨nVl.lo, nVh.hi⟩
  by_cases hg0 : (nV.posGuard && o0.posGuard && SInt.ble SInt.zero a1.lo) = true
  · simp only [hg0, ↓reduceIte] at h
    simp only [Bool.and_eq_true] at hg0
    rcases hg0 with ⟨⟨hnV_pg, ho0_pg⟩, ha1_b⟩
    have ho0_pos : 0 < o0.lo.toReal := (DInterval.posGuard_iff o0).mp ho0_pg
    have ha1_nn : 0 ≤ a1.lo.toReal := by
      have hb := (SInt.ble_iff_toReal_le SInt.zero a1.lo).mp ha1_b; rwa [SInt.toReal_zero] at hb
    cases hprods : buildIncProductsDI hiI qLo plLo o0 a1 ulI uhI [2, 3, 4, 6, 8] with
    | none => rw [hprods] at h; simp at h
    | some prods =>
      rw [hprods] at h; dsimp only at h
      have hqLo_m : qLo.mem (1 - puI.hi.toReal) := by
        simpa [qLo, one] using DInterval.mem_sub (DInterval.mem_ofNat 1) (pt_mem puI.hi)
      have hprs := buildIncProductsDI_sound hP
        (pt_mem plI.lo) (hplI.1.trans hp_box.1)
        hqLo_m (by linarith [hp_box.2, hpuI.2])
        hhiI hhi_ge hlam_nn (hal0.trans hα_box.1) (hα_box.2.trans hah1)
        ho0_m ho0_pos ha1_m ha1_nn hulI huhI hLo0 hLo1
        (by dsimp [p, lam, s]; linarith [hs0_eq])
        (by dsimp [p, lam, s]; linarith [hs1_eq]) hprods
      cases hloop : incomingLoopDI k pl pu pI lamI alI ahI alphaI ulI uhI s0I s1I nV prods
          (Nat.sub 5 k) (Nat.add k 1) with
      | none => rw [hloop] at h; simp at h
      | some incTriple =>
        rcases incTriple with ⟨incR, incL, incLip⟩
        rw [hloop] at h; dsimp only at h
        have hnV_mem : nV.mem (5 * (p * (1 - p))) :=
          ⟨hnVl_m.1.trans hnVl, hnVh.trans hnVh_m.2⟩
        obtain ⟨hloopR, hloopL⟩ := incomingLoopDI_sound hP hpl_v hpu_v (by linarith) hp_box hpI
          hlamI halI hahI hal0 hah1 hα_box halphaI hulI huhI hu hs0I hs1I hs0_eq hs1_eq
          hnV_mem hnV_pg hprs
          (Nat.sub 5 k) (Nat.add k 1) (fun _ => Nat.lt_succ_self k)
          (by change (k + 1) + (5 - k) ≤ 6; omega) hloop
        have hico_eq : Finset.Ico (Nat.add k 1) (Nat.add k 1 + Nat.sub 5 k) = Finset.Ico (k + 1) 6 := by
          change Finset.Ico (k + 1) (k + 1 + (5 - k)) = Finset.Ico (k + 1) 6
          rcases eq_or_lt_of_le hk with rfl | hlt
          · simp
          · congr 1; omega
        rw [hico_eq] at hloopR hloopL
        set incSum := ∑ j ∈ Finset.Ico (k + 1) 6,
          signBinomWeight 5 p j *
            μ_pair.real {ω | commonNoiseSum 5 j (fun i => (ω i).1) (fun i => (ω i).2) ≤
              u - ((j : ℝ) - (k : ℝ))}
        have hPhi_mono : gaussianCDF (((k : ℝ) + ul - 5 * p) / sr) ≤
            gaussianCDF (((k : ℝ) + u - 5 * p) / sr) :=
          gaussianCDF_mono (div_le_div_of_nonneg_right (by linarith [hu.1]) hsr_pos.le)
        set expDen := DInterval.mulNat 2 (DInterval.add nVl ⟨loI.lo, loI.lo⟩)
        cases hexpDen : expDen.posGuard with
        | false => rw [hexpDen] at h; simp at h
        | true =>
          simp only [hexpDen, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
          set t1 := DInterval.sub (DInterval.add (DInterval.ofNat k) ulI) (DInterval.mulNat 5 puI)
          set t2 := DInterval.sub (DInterval.add (DInterval.ofNat k) uhI) (DInterval.mulNat 5 plI)
          set tHi := SInt.max (SInt.max (SInt.absVal t1.lo) (SInt.absVal t1.hi))
                              (SInt.max (SInt.absVal t2.lo) (SInt.absVal t2.hi))
          set expArg := DInterval.divPos (DInterval.sq ⟨tHi, tHi⟩) expDen
          by_cases hexp10 : SInt.blt expArg.hi (DInterval.ofNat 10).lo = true
          · simp only [hexp10, ↓reduceIte] at h
            cases hsrD : DInterval.sqrtChecked (DInterval.add nVh ⟨hiI.hi, hiI.hi⟩) with
            | none => rw [hsrD] at h; simp at h
            | some srDen =>
              rw [hsrD] at h
              cases heNeg : expNeg64Checked expArg with
              | none => rw [heNeg] at h; simp at h
              | some eNeg =>
                rw [heNeg] at h; dsimp only at h
                cases hsrDp : srDen.posGuard with
                | false => rw [hsrDp] at h; simp at h
                | true =>
                  simp only [hsrDp, ↓reduceIte] at h; injection h with h'
                  rcases Prod.mk.inj h' with ⟨hTot, h2⟩
                  rcases Prod.mk.inj h2 with ⟨rfl, h3⟩
                  rcases Prod.mk.inj h3 with ⟨rfl, rfl⟩
                  set gLipS := (DInterval.divPos (DInterval.mul phi0DI eNeg) srDen).lo
                  have ht1_m : t1.mem ((k : ℝ) + ul - 5 * pu.toReal) := by
                    simpa [t1] using DInterval.mem_sub
                      (DInterval.mem_add (DInterval.mem_ofNat k) hulI) (DInterval.mem_mulNat 5 hpuI)
                  have ht2_m : t2.mem ((k : ℝ) + uh - 5 * pl.toReal) := by
                    simpa [t2] using DInterval.mem_sub
                      (DInterval.mem_add (DInterval.mem_ofNat k) huhI) (DInterval.mem_mulNat 5 hplI)
                  have htHi_ge : ∀ x ∈ Icc ul u, |(k : ℝ) + x - 5 * p| ≤ tHi.toReal := by
                    intro x hx
                    have hx_lo : t1.lo.toReal ≤ (k : ℝ) + x - 5 * p := by
                      linarith [ht1_m.1, hx.1, hp_box.2]
                    have hx_hi : (k : ℝ) + x - 5 * p ≤ t2.hi.toReal := by
                      linarith [ht2_m.2, hx.2, hu.2, hp_box.1]
                    dsimp [tHi]
                    simp only [SInt.toReal_max, SInt.toReal_absVal]
                    have hm1 : |t1.lo.toReal| ≤
                        max (max |t1.lo.toReal| |t1.hi.toReal|) (max |t2.lo.toReal| |t2.hi.toReal|) :=
                      (le_max_left _ _).trans (le_max_left _ _)
                    have hm2 : |t2.hi.toReal| ≤
                        max (max |t1.lo.toReal| |t1.hi.toReal|) (max |t2.lo.toReal| |t2.hi.toReal|) :=
                      (le_max_right _ _).trans (le_max_right _ _)
                    rw [abs_le]
                    exact ⟨by linarith [neg_abs_le t1.lo.toReal],
                      by linarith [le_abs_self t2.hi.toReal]⟩
                  set denLo_val := 2 * (nvl_r + loI.lo.toReal)
                  have hexpDen_m : expDen.mem denLo_val := by
                    simpa [expDen, denLo_val] using DInterval.mem_mulNat 2
                      (DInterval.mem_add hnVl_m (pt_mem loI.lo))
                  have hdenLo_pos : 0 < denLo_val := DInterval.pos_of_posGuard hexpDen hexpDen_m
                  have hdenLo_le : denLo_val ≤ 2 * sr ^ 2 := by
                    rw [hsr_sq]; dsimp [denLo_val]; linarith [hnVl, hlo_le]
                  have hexpArg_m : expArg.mem (tHi.toReal ^ 2 / denLo_val) :=
                    DInterval.mem_divPos hexpDen (DInterval.mem_sq (pt_mem tHi)) hexpDen_m
                  have heNeg_m := mem_expNeg64Checked heNeg hexpArg_m
                  have hsrHi_ge : sr ^ 2 ≤ nvh_r + hiI.hi.toReal := by
                    rw [hsr_sq]; linarith [hnVh, hhi_ge, hhiI.2]
                  have hsrD_m := DInterval.mem_sqrtChecked hsrD
                    (DInterval.mem_add hnVh_m (pt_mem hiI.hi))
                  have hgLip_m := DInterval.mem_divPos hsrDp
                    (DInterval.mem_mul mem_phi0DI heNeg_m) hsrD_m
                  have hgLip_deriv : ∀ x ∈ Icc ul u,
                      gLipS.toReal ≤ gaussianPDFReal 0 1 (((k : ℝ) + x - 5 * p) / sr) / sr := by
                    intro x hx
                    have habs := htHi_ge x hx
                    have hsq_le : ((k : ℝ) + x - 5 * p) ^ 2 ≤ tHi.toReal ^ 2 := by
                      have := pow_le_pow_left₀ (abs_nonneg _) habs 2
                      rwa [sq_abs] at this
                    have harg_le : (((k : ℝ) + x - 5 * p) / sr) ^ 2 / 2 ≤
                        tHi.toReal ^ 2 / denLo_val := by
                      have hid : (((k : ℝ) + x - 5 * p) / sr) ^ 2 / 2 =
                          ((k : ℝ) + x - 5 * p) ^ 2 / (2 * sr ^ 2) := by ring
                      rw [hid]
                      exact (div_le_div_of_nonneg_right hsq_le (by positivity)).trans
                        (div_le_div_of_nonneg_left (sq_nonneg _) hdenLo_pos hdenLo_le)
                    have hexp_ge : Real.exp (-(tHi.toReal ^ 2 / denLo_val)) ≤
                        Real.exp (-(((k : ℝ) + x - 5 * p) / sr) ^ 2 / 2) :=
                      Real.exp_le_exp.mpr (by linarith)
                    have h1 : gLipS.toReal ≤
                        (gaussianPDFReal 0 1 0 * Real.exp (-(tHi.toReal ^ 2 / denLo_val))) /
                          Real.sqrt (nvh_r + hiI.hi.toReal) := hgLip_m.1
                    have h2 : (gaussianPDFReal 0 1 0 * Real.exp (-(tHi.toReal ^ 2 / denLo_val))) /
                          Real.sqrt (nvh_r + hiI.hi.toReal) ≤
                        gaussianPDFReal 0 1 (((k : ℝ) + x - 5 * p) / sr) / sr := by
                      rw [gaussianPDFReal_std_eq (((k : ℝ) + x - 5 * p) / sr)]
                      have hnum_le : gaussianPDFReal 0 1 0 * Real.exp (-(tHi.toReal ^ 2 / denLo_val)) ≤
                          gaussianPDFReal 0 1 0 * Real.exp (-(((k : ℝ) + x - 5 * p) / sr) ^ 2 / 2) :=
                        mul_le_mul_of_nonneg_left hexp_ge (gaussianPDFReal_nonneg 0 1 0)
                      have hsr_sqrt : sr ≤ Real.sqrt (nvh_r + hiI.hi.toReal) := by
                        rw [← Real.sqrt_sq hsr_pos.le]; exact Real.sqrt_le_sqrt hsrHi_ge
                      exact (div_le_div_of_nonneg_right hnum_le (Real.sqrt_nonneg _)).trans
                        (div_le_div_of_nonneg_left
                          (mul_nonneg (gaussianPDFReal_nonneg 0 1 0) (Real.exp_pos _).le)
                          hsr_pos hsr_sqrt)
                    exact h1.trans h2
                  have hPhi_lip : gLipS.toReal * (u - ul) ≤
                      gaussianCDF (((k : ℝ) + u - 5 * p) / sr) -
                        gaussianCDF (((k : ℝ) + ul - 5 * p) / sr) := by
                    let g : ℝ → ℝ := fun x =>
                      gaussianCDF (((k : ℝ) + x - 5 * p) / sr) - gLipS.toReal * x
                    let g' : ℝ → ℝ := fun x =>
                      gaussianPDFReal 0 1 (((k : ℝ) + x - 5 * p) / sr) / sr - gLipS.toReal
                    have hmono : MonotoneOn g (Icc ul u) := by
                      refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := g') (convex_Icc ul u) ?_ ?_ ?_
                      · intro x _; dsimp [g]
                        exact (((hasDerivAt_gaussianCDF _).continuousAt.comp
                          (by fun_prop : ContinuousAt (fun y : ℝ => ((k : ℝ) + y - 5 * p) / sr) x)).sub
                          (continuousAt_const.mul continuousAt_id)).continuousWithinAt
                      · intro x _
                        have hin : HasDerivAt (fun y : ℝ => ((k : ℝ) + y - 5 * p) / sr) (1 / sr) x := by
                          have h1 : HasDerivAt (fun y : ℝ => (k : ℝ) + y - 5 * p) 1 x := by
                            simpa using ((hasDerivAt_id x).const_add (k : ℝ)).sub_const (5 * p)
                          exact h1.div_const sr
                        have hd_c : HasDerivAt (fun y : ℝ => gaussianCDF (((k : ℝ) + y - 5 * p) / sr))
                            (gaussianPDFReal 0 1 (((k : ℝ) + x - 5 * p) / sr) / sr) x :=
                          ((hasDerivAt_gaussianCDF _).comp x hin).congr_deriv (by ring)
                        have hdlip : HasDerivAt (fun y : ℝ => gLipS.toReal * y) gLipS.toReal x := by
                          simpa using (hasDerivAt_id x).const_mul gLipS.toReal
                        exact (hd_c.sub hdlip).hasDerivWithinAt
                      · intro x hx
                        dsimp [g']; linarith [hgLip_deriv x (interior_subset hx)]
                    have hle := hmono ⟨le_rfl, hu.1⟩ ⟨hu.1, le_rfl⟩ hu.1
                    dsimp [g] at hle; linarith
                  have haff_bound :
                      incSum - gaussianCDF (((k : ℝ) + u - 5 * p) / sr) ≤
                        incL.toReal - gaussianCDF (((k : ℝ) + ul - 5 * p) / sr) +
                          (incLip.toReal - gLipS.toReal) * (u - ul) := by
                    linarith [hloopL, hPhi_lip]
                  have htot_bound :
                      incSum - gaussianCDF (((k : ℝ) + u - 5 * p) / sr) ≤
                        incTot.toReal - gaussianCDF (((k : ℝ) + ul - 5 * p) / sr) := by
                    subst hTot
                    by_cases hcmp : SInt.ble incLip gLipS = true
                    · simp only [hcmp, ↓reduceIte, SInt.toReal_min]
                      have hle_lip := (SInt.ble_iff_toReal_le incLip gLipS).mp hcmp
                      have hneg_drift : (incLip.toReal - gLipS.toReal) * (u - ul) ≤ 0 :=
                        mul_nonpos_of_nonpos_of_nonneg (by linarith) (sub_nonneg.mpr hu.1)
                      rcases min_cases incR.toReal incL.toReal with ⟨hm, _⟩ | ⟨hm, _⟩ <;> linarith
                    · simp only [hcmp, Bool.false_eq_true, ↓reduceIte]
                      linarith [hloopR, hPhi_mono]
                  exact ⟨htot_bound, haff_bound⟩
          · simp only [hexp10, Bool.false_eq_true, ↓reduceIte] at h
            injection h with h'
            rcases Prod.mk.inj h' with ⟨rfl, h2⟩
            rcases Prod.mk.inj h2 with ⟨rfl, h3⟩
            rcases Prod.mk.inj h3 with ⟨rfl, rfl⟩
            rw [SInt.toReal_zero, sub_zero]
            exact ⟨by linarith, by linarith⟩
  · simp [hg0] at h

/-! ## 5. `centeredBinomGauss5DI_sound`, Farkas Dual Helpers, Outward Noise & Central Gap -/

private theorem signBinomCDF5_deriv_eq_div {k : Nat} (hk : k ≤ 5) {x : ℝ} (hx1 : x ≠ 1) :
    HasDerivAt (fun t : ℝ => ∑ j ∈ Finset.range (k + 1), signBinomWeight 5 t j)
      (-(((5 - k : ℕ) : ℝ) * signBinomWeight 5 x k / (1 - x))) x := by
  have hsub1 : 1 - x ≠ 0 := sub_ne_zero.mpr hx1.symm
  rcases eq_or_lt_of_le hk with rfl | hlt
  · have hfn : (fun t : ℝ => ∑ j ∈ Finset.range (5 + 1), signBinomWeight 5 t j) = fun _ => 1 := by
      funext t; exact signBinomCDF_eq_one_of_le le_rfl t
    rw [hfn]; simpa using hasDerivAt_const x (1 : ℝ)
  · refine (hasDerivAt_signBinomCDF hlt x).congr_deriv ?_
    change -((5 : ℕ) : ℝ) * signBinomWeight 4 x k = _
    have habs : ((5 - k : ℕ) : ℝ) * (Nat.choose 5 k : ℝ) = 5 * (Nat.choose 4 k : ℝ) := by
      rcases k with _ | _ | _ | _ | _ | k <;> try omega
      all_goals norm_num [Nat.choose]
    unfold signBinomWeight
    have hpow : (1 - x) ^ (5 - k) = (1 - x) ^ (4 - k) * (1 - x) := by
      have : 5 - k = (4 - k) + 1 := by omega
      rw [this, pow_succ]
    rw [hpow]
    have hdiv : ((5 - k : ℕ) : ℝ) * ((Nat.choose 5 k : ℝ) * x ^ k * ((1 - x) ^ (4 - k) * (1 - x))) / (1 - x) =
        ((5 - k : ℕ) : ℝ) * (Nat.choose 5 k : ℝ) * x ^ k * (1 - x) ^ (4 - k) := by
      have : ((5 - k : ℕ) : ℝ) * ((Nat.choose 5 k : ℝ) * x ^ k * ((1 - x) ^ (4 - k) * (1 - x))) =
          (((5 - k : ℕ) : ℝ) * (Nat.choose 5 k : ℝ) * x ^ k * (1 - x) ^ (4 - k)) * (1 - x) := by ring
      rw [this, mul_div_cancel_right₀ _ hsub1]
    rw [hdiv, habs]; push_cast; ring

private theorem centeredBinomGaussEndDI_sound {k : Nat} (hk : k ≤ 5)
    {pI pmI wI vmI cdfMid bd ulI nVl nVh lamEnd : DInterval} {out : SInt}
    {pl_r pu_r p pm w ul lam0 nvl_r nvh_r : ℝ}
    (h : centeredBinomGaussEndDI k pI pmI wI vmI cdfMid bd ulI nVl nVh lamEnd = some out)
    (hpl0 : 0 < pl_r) (hpu1 : pu_r < 1) (hp_box : p ∈ Icc pl_r pu_r)
    (hpm_eq : pm = (pl_r + pu_r) / 2) (hw_eq : w = (pu_r - pl_r) / 2)
    (hpI : ∀ x ∈ Icc pl_r pu_r, pI.mem x)
    (hpmI : pmI.mem pm) (hwI : wI.mem w)
    (hvmI : vmI.mem (pm * (1 - pm)))
    (hcdfMid : cdfMid.mem (∑ j ∈ Finset.range (k + 1), signBinomWeight 5 pm j))
    (hbd : ∀ x ∈ Icc pl_r pu_r, bd.mem (-(((5 - k : ℕ) : ℝ) * signBinomWeight 5 x k / (1 - x))))
    (hulI : ulI.mem ul)
    (hnVl_m : nVl.mem nvl_r) (hnVl : ∀ x ∈ Icc pl_r pu_r, nvl_r ≤ 5 * (x * (1 - x)))
    (hnVh_m : nVh.mem nvh_r) (hnVh : ∀ x ∈ Icc pl_r pu_r, 5 * (x * (1 - x)) ≤ nvh_r)
    (hlam0_nn : 0 ≤ lam0) (hlamEnd : lamEnd.mem lam0) :
    (∑ j ∈ Finset.range (k + 1), signBinomWeight 5 p j) -
        gaussianCDF (((k : ℝ) + ul - 5 * p) / Real.sqrt (5 * (p * (1 - p)) + lam0)) ≤
      out.toReal := by
  unfold centeredBinomGaussEndDI at h
  set denLo := (DInterval.add nVl lamEnd).lo
  set denHi := (DInterval.add nVh lamEnd).hi
  by_cases hb0 : SInt.ble denLo denHi = true
  · simp only [hb0, ↓reduceIte] at h
    set denC : DInterval := ⟨denLo, denHi⟩
    cases hdcp : denC.posGuard with
    | false => rw [hdcp] at h; simp at h
    | true =>
      simp only [hdcp, ↓reduceIte] at h
      cases hsr : DInterval.sqrtChecked denC with
      | none => rw [hsr] at h; simp at h
      | some srC =>
        rw [hsr] at h; dsimp only at h
        cases hsrp : srC.posGuard with
        | false => rw [hsrp] at h; simp at h
        | true =>
          simp only [hsrp, ↓reduceIte] at h
          set numC := DInterval.sub (DInterval.add (DInterval.ofNat k) ulI) (DInterval.mulNat 5 pI)
          set twoDen := DInterval.mulNat 2 denC
          set twoDenSr := DInterval.mul twoDen srC
          by_cases htd : (twoDen.posGuard && twoDenSr.posGuard) = true
          · simp only [htd, ↓reduceIte] at h
            simp only [Bool.and_eq_true] at htd
            rcases htd with ⟨htd_pg, htds_pg⟩
            cases hePhi : expNeg64Checked (DInterval.divPos (DInterval.sq numC) twoDen) with
            | none => rw [hePhi] at h; simp at h
            | some ePhi =>
              rw [hePhi] at h; dsimp only at h
              set phiC := DInterval.mul phi0DI ePhi
              set one := DInterval.ofNat 1
              set termInner := DInterval.add
                (DInterval.divPos (DInterval.ofNat 5) srC)
                (DInterval.divPos
                  (DInterval.mul (DInterval.mulNat 5 numC) (DInterval.sub one (DInterval.mulNat 2 pI)))
                  twoDenSr)
              set derivC := DInterval.add bd (DInterval.mul phiC termInner)
              set devMag := SInt.max (SInt.absVal derivC.lo) (SInt.absVal derivC.hi)
              set devS := (DInterval.mul ⟨devMag, devMag⟩ wI).hi
              set numMid := DInterval.sub (DInterval.add (DInterval.ofNat k) ulI) (DInterval.mulNat 5 pmI)
              set denMid := DInterval.add (DInterval.mulNat 5 vmI) lamEnd
              cases hnorm : normalLowerDI numMid denMid with
              | none => rw [hnorm] at h; simp at h
              | some normMidLo =>
                rw [hnorm] at h; injection h with h'; subst h'
                have hpm_box : pm ∈ Icc pl_r pu_r := by
                  rw [hpm_eq]; exact ⟨by linarith [hp_box.1, hp_box.2], by linarith [hp_box.1, hp_box.2]⟩
                have hw_nn : 0 ≤ w := by rw [hw_eq]; linarith [hp_box.1, hp_box.2]
                have hp_sub_pm : |p - pm| ≤ w := by
                  rw [hpm_eq, hw_eq, abs_le]
                  exact ⟨by linarith [hp_box.1], by linarith [hp_box.2]⟩
                let f : ℝ → ℝ := fun x =>
                  (∑ j ∈ Finset.range (k + 1), signBinomWeight 5 x j) -
                    gaussianCDF (((k : ℝ) + ul - 5 * x) / Real.sqrt (5 * (x * (1 - x)) + lam0))
                let f' : ℝ → ℝ := fun x =>
                  -(((5 - k : ℕ) : ℝ) * signBinomWeight 5 x k / (1 - x)) +
                    gaussianPDFReal 0 1 (((k : ℝ) + ul - 5 * x) / Real.sqrt (5 * (x * (1 - x)) + lam0)) *
                      (5 / Real.sqrt (5 * (x * (1 - x)) + lam0) +
                        5 * ((k : ℝ) + ul - 5 * x) * (1 - 2 * x) /
                          (2 * (5 * (x * (1 - x)) + lam0) * Real.sqrt (5 * (x * (1 - x)) + lam0)))
                have hdenC_m : ∀ x ∈ Icc pl_r pu_r, denC.mem (5 * (x * (1 - x)) + lam0) := by
                  intro x hx
                  have hlo := (DInterval.mem_add hnVl_m hlamEnd).1
                  have hhi := (DInterval.mem_add hnVh_m hlamEnd).2
                  have h1 : nvl_r + lam0 ≤ 5 * (x * (1 - x)) + lam0 := by have := hnVl x hx; linarith
                  have h2 : 5 * (x * (1 - x)) + lam0 ≤ nvh_r + lam0 := by have := hnVh x hx; linarith
                  exact ⟨hlo.trans h1, h2.trans hhi⟩
                have hf_deriv : ∀ x ∈ Icc pl_r pu_r, HasDerivAt f (f' x) x := by
                  intro x hx
                  have hx_pos : 0 < x := hpl0.trans_le hx.1
                  have hx_lt1 : x < 1 := hx.2.trans_lt hpu1
                  set Dx := 5 * (x * (1 - x)) + lam0
                  have hDx_pos : 0 < Dx := by
                    have : 0 < x * (1 - x) := mul_pos hx_pos (sub_pos.mpr hx_lt1)
                    dsimp [Dx]; positivity
                  have hSx_pos : 0 < Real.sqrt Dx := Real.sqrt_pos.mpr hDx_pos
                  have hd_bin := signBinomCDF5_deriv_eq_div hk hx_lt1.ne
                  have hd_N : HasDerivAt (fun y : ℝ => (k : ℝ) + ul - 5 * y) (-5) x := by
                    have h1 : HasDerivAt (fun y : ℝ => 5 * y) 5 x := by
                      simpa using (hasDerivAt_id x).const_mul (5 : ℝ)
                    exact (h1.const_sub ((k : ℝ) + ul)).congr_deriv (by ring)
                  have hd_D : HasDerivAt (fun y : ℝ => 5 * (y * (1 - y)) + lam0) (5 * (1 - 2 * x)) x := by
                    have hrew : (fun y : ℝ => 5 * (y * (1 - y)) + lam0) =
                        fun y => (5 * y - 5 * y ^ 2) + lam0 := by funext y; ring
                    rw [hrew]
                    have h1 : HasDerivAt (fun y : ℝ => 5 * y) 5 x := by
                      simpa using (hasDerivAt_id x).const_mul (5 : ℝ)
                    have h2 : HasDerivAt (fun y : ℝ => 5 * y ^ 2) (10 * x) x :=
                      ((hasDerivAt_pow 2 x).const_mul (5 : ℝ)).congr_deriv (by ring)
                    exact ((h1.sub h2).add_const lam0).congr_deriv (by ring)
                  have hd_S : HasDerivAt (fun y : ℝ => Real.sqrt (5 * (y * (1 - y)) + lam0))
                      (5 * (1 - 2 * x) / (2 * Real.sqrt Dx)) x :=
                    hd_D.sqrt hDx_pos.ne'
                  have hd_quot : HasDerivAt
                      (fun y : ℝ => ((k : ℝ) + ul - 5 * y) / Real.sqrt (5 * (y * (1 - y)) + lam0))
                      (-(5 / Real.sqrt Dx +
                        5 * ((k : ℝ) + ul - 5 * x) * (1 - 2 * x) /
                          (2 * Dx * Real.sqrt Dx))) x := by
                    refine (hd_N.div hd_S hSx_pos.ne').congr_deriv ?_
                    change (-5 * Real.sqrt Dx - ((k : ℝ) + ul - 5 * x) * (5 * (1 - 2 * x) / (2 * Real.sqrt Dx))) /
                        Real.sqrt Dx ^ 2 =
                      -(5 / Real.sqrt Dx + 5 * ((k : ℝ) + ul - 5 * x) * (1 - 2 * x) / (2 * Dx * Real.sqrt Dx))
                    set S := Real.sqrt Dx
                    have hsqS : S ^ 2 = Dx := Real.sq_sqrt hDx_pos.le
                    have hDx_ne : Dx ≠ 0 := hDx_pos.ne'
                    have hS_ne : S ≠ 0 := hSx_pos.ne'
                    clear_value S Dx
                    field_simp [hDx_ne, hS_ne]
                    rw [hsqS]; ring
                  have hd_Phi := (hasDerivAt_gaussianCDF _).comp x hd_quot
                  exact (hd_bin.sub hd_Phi).congr_deriv (by dsimp [f', Dx]; ring)
                have hf'_bound : ∀ x ∈ Icc pl_r pu_r, ‖f' x‖ ≤ devMag.toReal := by
                  intro x hx
                  have hx_pos : 0 < x := hpl0.trans_le hx.1
                  have hx_lt1 : x < 1 := hx.2.trans_lt hpu1
                  set Dx := 5 * (x * (1 - x)) + lam0
                  have hDx_pos : 0 < Dx := by
                    have : 0 < x * (1 - x) := mul_pos hx_pos (sub_pos.mpr hx_lt1)
                    dsimp [Dx]; positivity
                  set Sx := Real.sqrt Dx
                  set Nx := (k : ℝ) + ul - 5 * x
                  have hden_x := hdenC_m x hx
                  have hsr_x := DInterval.mem_sqrtChecked hsr hden_x
                  have hnum_x : numC.mem Nx := by
                    simpa [numC, Nx] using DInterval.mem_sub
                      (DInterval.mem_add (DInterval.mem_ofNat k) hulI)
                      (DInterval.mem_mulNat 5 (hpI x hx))
                  have h2den_x : twoDen.mem (2 * Dx) := by
                    simpa [twoDen] using DInterval.mem_mulNat 2 hden_x
                  have h2densr_x : twoDenSr.mem (2 * Dx * Sx) :=
                    DInterval.mem_mul h2den_x hsr_x
                  have harg_eq : Nx ^ 2 / (2 * Dx) = (Nx / Sx) ^ 2 / 2 := by
                    have hsqS : Sx ^ 2 = Dx := Real.sq_sqrt hDx_pos.le
                    have hSx_ne : Sx ≠ 0 := (Real.sqrt_pos.mpr hDx_pos).ne'
                    field_simp [hDx_pos.ne', hSx_ne]
                    rw [hsqS]
                  have hePhi_x := mem_expNeg64Checked hePhi
                    (DInterval.mem_divPos htd_pg (DInterval.mem_sq hnum_x) h2den_x)
                  have hphi_x : phiC.mem (gaussianPDFReal 0 1 (Nx / Sx)) := by
                    rw [gaussianPDFReal_std_eq, neg_div, ← harg_eq]
                    exact DInterval.mem_mul mem_phi0DI hePhi_x
                  have hinner_x : termInner.mem (5 / Sx + 5 * Nx * (1 - 2 * x) / (2 * Dx * Sx)) := by
                    have ht1 := DInterval.mem_divPos hsrp (DInterval.mem_ofNat 5) hsr_x
                    have ht2 := DInterval.mem_divPos htds_pg
                      (DInterval.mem_mul (DInterval.mem_mulNat 5 hnum_x)
                        (DInterval.mem_sub (DInterval.mem_ofNat 1) (DInterval.mem_mulNat 2 (hpI x hx))))
                      h2densr_x
                    simpa [termInner, one, mul_assoc] using DInterval.mem_add ht1 ht2
                  have hderiv_x : derivC.mem (f' x) :=
                    DInterval.mem_add (hbd x hx) (DInterval.mem_mul hphi_x hinner_x)
                  rw [Real.norm_eq_abs, abs_le]
                  dsimp [devMag]
                  simp only [SInt.toReal_max, SInt.toReal_absVal]
                  exact ⟨by linarith [hderiv_x.1, neg_abs_le derivC.lo.toReal,
                              le_max_left |derivC.lo.toReal| |derivC.hi.toReal|],
                    by linarith [hderiv_x.2, le_abs_self derivC.hi.toReal,
                              le_max_right |derivC.lo.toReal| |derivC.hi.toReal|]⟩
                have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
                  (fun x hx => (hf_deriv x hx).hasDerivWithinAt) hf'_bound
                  (convex_Icc pl_r pu_r) hpm_box hp_box
                rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
                have hdevMag_nn : 0 ≤ devMag.toReal := by
                  dsimp [devMag]; rw [SInt.toReal_max, SInt.toReal_absVal]
                  exact (abs_nonneg _).trans (le_max_left _ _)
                have hdev_le : |f p - f pm| ≤ devS.toReal := by
                  have hm := DInterval.mem_mul (pt_mem devMag) hwI
                  exact hmvt.trans ((mul_le_mul_of_nonneg_left hp_sub_pm hdevMag_nn).trans hm.2)
                have hnumMid_m : numMid.mem ((k : ℝ) + ul - 5 * pm) := by
                  simpa [numMid] using DInterval.mem_sub
                    (DInterval.mem_add (DInterval.mem_ofNat k) hulI) (DInterval.mem_mulNat 5 hpmI)
                have hdenMid_m : denMid.mem (5 * (pm * (1 - pm)) + lam0) := by
                  simpa [denMid] using DInterval.mem_add (DInterval.mem_mulNat 5 hvmI) hlamEnd
                have hnorm_lo := normalLowerDI_sound hnorm hnumMid_m hdenMid_m
                have hfpm_le : f pm ≤ (DInterval.sub cdfMid ⟨normMidLo, normMidLo⟩).hi.toReal := by
                  have hm := DInterval.mem_sub hcdfMid (pt_mem normMidLo)
                  dsimp [f]; linarith [hm.2, hnorm_lo]
                rw [SInt.toReal_add]
                have hf_diff : f p - f pm ≤ |f p - f pm| := le_abs_self _
                dsimp [f] at hfpm_le hf_diff
                linarith
          · simp [htd] at h
  · simp [hb0] at h

theorem centeredBinomGauss5DI_sound {k : Nat} (hk : k ≤ 5) {pl pu : URat}
    {plI puI pI loI hiI ulI nVl nVh : DInterval} {out : SInt}
    {p lo_r hi_r lam ul u nvl_r nvh_r : ℝ}
    (h : centeredBinomGauss5DI k pl pu plI puI pI loI hiI ulI nVl nVh = some out)
    (hpl_pos : pl.pos = true) (hpu_v : pu.valid = true) (hpu_lt1 : pu.toReal < 1)
    (hp_box : p ∈ Icc pl.toReal pu.toReal)
    (hplI : plI.mem pl.toReal) (hpuI : puI.mem pu.toReal)
    (hpI : ∀ x ∈ Icc pl.toReal pu.toReal, pI.mem x)
    (hlo_nn : 0 ≤ lo_r) (hloI : loI.mem lo_r) (hhiI : hiI.mem hi_r)
    (hlam : lam ∈ Icc lo_r hi_r)
    (hulI : ulI.mem ul) (hu_ge : ul ≤ u)
    (hnVl_m : nVl.mem nvl_r)
    (hnVl : ∀ x ∈ Icc pl.toReal pu.toReal, nvl_r ≤ 5 * (x * (1 - x)))
    (hnVh_m : nVh.mem nvh_r)
    (hnVh : ∀ x ∈ Icc pl.toReal pu.toReal, 5 * (x * (1 - x)) ≤ nvh_r) :
    (∑ j ∈ Finset.range (k + 1), signBinomWeight 5 p j) -
        gaussianCDF (((k : ℝ) + u - 5 * p) / Real.sqrt (5 * (p * (1 - p)) + lam)) ≤
      out.toReal := by
  have hpl_v : pl.valid = true := URat.valid_of_pos hpl_pos
  have hpl_gt0 : 0 < pl.toReal := URat.toReal_pos_of_pos hpl_pos
  unfold centeredBinomGauss5DI at h
  dsimp only at h
  set pmI := DInterval.divNat (DInterval.add plI puI) 2
  set wI := DInterval.divNat (DInterval.sub puI plI) 2
  set one := DInterval.ofNat 1
  set oneSubP := DInterval.sub one pI
  cases hosp : oneSubP.posGuard with
  | false => simp [hosp] at h
  | true =>
    simp only [hosp, ↓reduceIte] at h
    set cdfMid := binom5CdfMidAux pmI (Nat.add k 1)
    set bk := binom5MassBoundsDI pl pu k
    set bd := DInterval.neg (DInterval.divPos (DInterval.mulNat (Nat.sub 5 k) ⟨bk.1, bk.2⟩) oneSubP)
    set vmI := DInterval.mul pmI (DInterval.sub one pmI)
    cases hLo : centeredBinomGaussEndDI k pI pmI wI vmI cdfMid bd ulI nVl nVh loI with
    | none => rw [hLo] at h; simp at h
    | some ansLo =>
      rw [hLo] at h
      cases hHi : centeredBinomGaussEndDI k pI pmI wI vmI cdfMid bd ulI nVl nVh hiI with
      | none => rw [hHi] at h; simp at h
      | some ansHi =>
        rw [hHi] at h; injection h with h'; subst h'
        set pm := (pl.toReal + pu.toReal) / 2
        set w := (pu.toReal - pl.toReal) / 2
        have hpmI : pmI.mem pm := DInterval.mem_divNat (DInterval.mem_add hplI hpuI) (by decide)
        have hwI : wI.mem w := DInterval.mem_divNat (DInterval.mem_sub hpuI hplI) (by decide)
        have hvmI : vmI.mem (pm * (1 - pm)) := by
          simpa [vmI, one] using DInterval.mem_mul hpmI (DInterval.mem_sub (DInterval.mem_ofNat 1) hpmI)
        have hcdfMid : cdfMid.mem (∑ j ∈ Finset.range (k + 1), signBinomWeight 5 pm j) :=
          mem_binom5CdfMidAux hpmI (k + 1)
        have hbd : ∀ x ∈ Icc pl.toReal pu.toReal,
            bd.mem (-(((5 - k : ℕ) : ℝ) * signBinomWeight 5 x k / (1 - x))) := by
          intro x hx
          have hbk_x := binom5MassBoundsDI_sound hpl_v hpu_v hpu_lt1.le hx hk
          have hosp_x : oneSubP.mem (1 - x) := by
            simpa [oneSubP, one] using DInterval.mem_sub (DInterval.mem_ofNat 1) (hpI x hx)
          exact DInterval.mem_neg
            (DInterval.mem_divPos hosp (DInterval.mem_mulNat (5 - k) hbk_x) hosp_x)
        have hendLo := centeredBinomGaussEndDI_sound hk hLo hpl_gt0 hpu_lt1 hp_box rfl rfl
          hpI hpmI hwI hvmI hcdfMid hbd hulI hnVl_m hnVl hnVh_m hnVh hlo_nn hloI
        have hendHi := centeredBinomGaussEndDI_sound hk hHi hpl_gt0 hpu_lt1 hp_box rfl rfl
          hpI hpmI hwI hvmI hcdfMid hbd hulI hnVl_m hnVl hnVh_m hnVh
          (hlo_nn.trans (hlam.1.trans hlam.2)) hhiI
        have hp_pos : 0 < p := hpl_gt0.trans_le hp_box.1
        have hp_lt1 : p < 1 := hp_box.2.trans_lt hpu_lt1
        have hv_pos : 0 < 5 * (p * (1 - p)) := by
          have : 0 < p * (1 - p) := mul_pos hp_pos (sub_pos.mpr hp_lt1)
          positivity
        have hden_lam_pos : 0 < Real.sqrt (5 * (p * (1 - p)) + lam) :=
          Real.sqrt_pos.mpr (by linarith [hlo_nn, hlam.1])
        have hden_lo_pos : 0 < Real.sqrt (5 * (p * (1 - p)) + lo_r) :=
          Real.sqrt_pos.mpr (by linarith)
        have hden_hi_pos : 0 < Real.sqrt (5 * (p * (1 - p)) + hi_r) :=
          Real.sqrt_pos.mpr (by linarith [hlo_nn, hlam.1, hlam.2])
        have hu_step : gaussianCDF (((k : ℝ) + ul - 5 * p) / Real.sqrt (5 * (p * (1 - p)) + lam)) ≤
            gaussianCDF (((k : ℝ) + u - 5 * p) / Real.sqrt (5 * (p * (1 - p)) + lam)) :=
          gaussianCDF_mono (div_le_div_of_nonneg_right (by linarith) hden_lam_pos.le)
        rw [SInt.toReal_max]
        rcases le_or_gt 0 ((k : ℝ) + ul - 5 * p) with hnum_nn | hnum_neg
        · have harg : ((k : ℝ) + ul - 5 * p) / Real.sqrt (5 * (p * (1 - p)) + hi_r) ≤
              ((k : ℝ) + ul - 5 * p) / Real.sqrt (5 * (p * (1 - p)) + lam) :=
            div_le_div_of_nonneg_left hnum_nn hden_lam_pos
              (Real.sqrt_le_sqrt (by linarith [hlam.2]))
          have hPhi := (gaussianCDF_mono harg).trans hu_step
          exact (by linarith : _ ≤ ansHi.toReal).trans (le_max_right _ _)
        · have harg : ((k : ℝ) + ul - 5 * p) / Real.sqrt (5 * (p * (1 - p)) + lo_r) ≤
              ((k : ℝ) + ul - 5 * p) / Real.sqrt (5 * (p * (1 - p)) + lam) := by
            rw [div_le_div_iff₀ hden_lo_pos hden_lam_pos]
            have hle_s : Real.sqrt (5 * (p * (1 - p)) + lo_r) ≤
                Real.sqrt (5 * (p * (1 - p)) + lam) :=
              Real.sqrt_le_sqrt (by linarith [hlam.1])
            nlinarith
          have hPhi := (gaussianCDF_mono harg).trans hu_step
          exact (by linarith : _ ≤ ansLo.toReal).trans (le_max_left _ _)

/-- Predicate stating that every `(pa, pb, pc)` in `planes` encloses a valid half-plane
`a * m0 + b * m1 ≤ c` satisfied by `(m0, m1)`. -/
def PlaneListValid (m0 m1 : ℝ) (planes : List (DInterval × DInterval × DInterval)) : Prop :=
  ∀ pl ∈ planes, ∃ a b c : ℝ, pl.1.mem a ∧ pl.2.1.mem b ∧ pl.2.2.mem c ∧ a * m0 + b * m1 ≤ c

theorem PlaneListValid.append {m0 m1 : ℝ}
    {p1 p2 : List (DInterval × DInterval × DInterval)}
    (h1 : PlaneListValid m0 m1 p1) (h2 : PlaneListValid m0 m1 p2) :
    PlaneListValid m0 m1 (p1 ++ p2) := by
  intro pl hpl
  rcases List.mem_append.mp hpl with hp1 | hp2
  · exact h1 pl hp1
  · exact h2 pl hp2

theorem dualAccumDI_sound {m0 m1 : ℝ}
    {planes : List (DInterval × DInterval × DInterval)}
    (hpl : PlaneListValid m0 m1 planes) (ws : List Nat) :
    let res := dualAccumDI planes ws
    ∃ C A B : ℝ, res.1.mem C ∧ res.2.1.mem A ∧ res.2.2.mem B ∧ A * m0 + B * m1 ≤ C := by
  induction planes generalizing ws with
  | nil =>
    exact ⟨0, 0, 0, DInterval.mem_zero, DInterval.mem_zero, DInterval.mem_zero, by ring_nf; exact le_rfl⟩
  | cons pl ps ih =>
    rcases pl with ⟨pa, pb, pc⟩
    cases ws with
    | nil =>
      exact ⟨0, 0, 0, DInterval.mem_zero, DInterval.mem_zero, DInterval.mem_zero, by ring_nf; exact le_rfl⟩
    | cons wn wns =>
      dsimp only [dualAccumDI]
      obtain ⟨C', A', B', hC', hA', hB', hineq'⟩ :=
        ih (fun q hq => hpl q (List.mem_cons_of_mem _ hq)) wns
      by_cases hwz : Nat.beq wn 0 = true
      · simp only [hwz, ↓reduceIte]
        exact ⟨C', A', B', hC', hA', hB', hineq'⟩
      · simp only [hwz, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨a, b, c, ha, hb, hc, habc⟩ := hpl (pa, pb, pc) List.mem_cons_self
        dsimp only at ha hb hc
        set w : ℝ := (⟨wn, 1000000⟩ : URat).toReal
        have hw_nn : 0 ≤ w := URat.toReal_nonneg _
        have hwI : (DInterval.ofURat ⟨wn, 1000000⟩).mem w := DInterval.mem_ofURat rfl
        refine ⟨w * c + C', w * a + A', w * b + B',
          DInterval.mem_add (DInterval.mem_mul hwI hc) hC',
          DInterval.mem_add (DInterval.mem_mul hwI ha) hA',
          DInterval.mem_add (DInterval.mem_mul hwI hb) hB', ?_⟩
        nlinarith [mul_le_mul_of_nonneg_left habc hw_nn]

theorem checkDualEmptyDI_sound {m0Box m1Box : DInterval} {m0 m1 : ℝ}
    {planes : List (DInterval × DInterval × DInterval)} {ws : List Nat}
    (hm0 : m0Box.mem m0) (hm1 : m1Box.mem m1) (hpl : PlaneListValid m0 m1 planes)
    (hempty : checkDualEmptyDI m0Box m1Box planes ws = true) : False := by
  unfold checkDualEmptyDI at hempty
  obtain ⟨C, A, B, hC, hA, hB, hineq⟩ := dualAccumDI_sound hpl ws
  set acc := dualAccumDI planes ws
  have htot := DInterval.mem_add
    (DInterval.mem_add hC (DInterval.mem_mul (DInterval.mem_neg hA) hm0))
    (DInterval.mem_mul (DInterval.mem_neg hB) hm1)
  have hlt := (SInt.blt_iff_toReal_lt _ SInt.zero).mp hempty
  rw [SInt.toReal_zero] at hlt
  linarith [htot.2, hineq]

theorem evalDualLinearHiDI_sound {m0Box m1Box : DInterval} {m0 m1 : ℝ}
    {planes : List (DInterval × DInterval × DInterval)}
    {bS : SInt} {cx cy : DInterval} {cx_r cy_r : ℝ} {ws : List Nat}
    (hm0 : m0Box.mem m0) (hm1 : m1Box.mem m1) (hpl : PlaneListValid m0 m1 planes)
    (hcx : cx.mem cx_r) (hcy : cy.mem cy_r) :
    bS.toReal + cx_r * m0 + cy_r * m1 ≤
      (evalDualLinearHiDI m0Box m1Box planes bS cx cy ws).toReal := by
  unfold evalDualLinearHiDI
  obtain ⟨C, A, B, hC, hA, hB, hineq⟩ := dualAccumDI_sound hpl ws
  have htot := DInterval.mem_add
    (DInterval.mem_add (pt_mem bS) hC)
    (DInterval.mem_add
      (DInterval.mem_mul (DInterval.mem_sub hcx hA) hm0)
      (DInterval.mem_mul (DInterval.mem_sub hcy hB) hm1))
  linarith [htot.2, hineq]

/-- Asymmetric outward sign-noise bounds from `∀ᵐ x ∂P, x ∈ Icc (-R_neg) R_pos`. -/
theorem signNoise_outward_bounds_of_ae_Icc {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) {R_neg R_pos o0_r o1_r : ℝ}
    (hsupp : ∀ᵐ x ∂(P : Measure ℝ), x ∈ Icc (-R_neg) R_pos)
    (ho0 : signScaleH P * R_neg - (P (Ioi (0 : ℝ)) : ℝ) ≤ o0_r)
    (ho1 : signScaleH P * R_pos - (1 - (P (Ioi (0 : ℝ)) : ℝ)) ≤ o1_r) :
    (∀ᵐ u ∂Mixture.negativeSignNoise P, -o0_r ≤ u) ∧
      (∀ᵐ u ∂Mixture.positiveSignNoise P, u ≤ o1_r) := by
  set p : ℝ := (P (Ioi (0 : ℝ)) : ℝ)
  set h : ℝ := signScaleH P
  set d : ℝ := Mixture.signGap P
  have hd_pos : 0 < d := Mixture.signGap_pos hP
  have hh_pos : 0 < h := signScaleH_pos hP
  have hc_eq : Mixture.signCenter P = -d * p := Mixture.signCenter_eq_neg_gap_mul_prob hP
  obtain ⟨hp_ne, hq_ne⟩ := hP.sign_partition_masses_ne_zero
  have hae_comp : ∀ (S : Set ℝ) {Q : ℝ → Prop}, P S ≠ 0 →
      (∀ᵐ x ∂(P : Measure ℝ).restrict S, Q x) →
      ∀ᵐ x ∂(Mixture.partitionComponent P S : Measure ℝ), Q x := by
    intro S Q hne hrest
    rw [ae_iff] at hrest ⊢
    have hsmul := congrArg (fun μ : Measure ℝ => μ {x | ¬ Q x})
      (Mixture.mass_smul_partitionComponent P S)
    simp only [Measure.smul_apply] at hsmul
    rw [hrest] at hsmul
    exact (smul_eq_zero.mp hsmul).resolve_left hne
  refine ⟨?_, ?_⟩
  · unfold Mixture.negativeSignNoise Mixture.partitionNoise
    rw [ae_map_iff (by fun_prop) measurableSet_Ici]
    filter_upwards [hae_comp (Ioi 0)ᶜ hq_ne (ae_restrict_of_ae hsupp)] with x hx
    rw [hc_eq]
    have hdiv : (x - -d * p) / d = h * x + p := by
      dsimp [h, d]; unfold signScaleH; field_simp [(Mixture.signGap_pos hP).ne']; ring
    rw [hdiv]
    have := mul_le_mul_of_nonneg_left hx.1 hh_pos.le
    linarith
  · unfold Mixture.positiveSignNoise Mixture.partitionNoise
    rw [ae_map_iff (by fun_prop) measurableSet_Iic]
    filter_upwards [hae_comp (Ioi 0) hp_ne (ae_restrict_of_ae hsupp)] with x hx
    rw [hc_eq]
    have hdiv : (x - (-d * p + d)) / d = h * x - (1 - p) := by
      dsimp [h, d]; unfold signScaleH; field_simp [(Mixture.signGap_pos hP).ne']; ring
    rw [hdiv]
    have := mul_le_mul_of_nonneg_left hx.2 hh_pos.le
    linarith

/-- Central-gap squared width lower bounds (`sq1` and `sq2` in `checkPanel039LeafDI`):
for any `StandardizedLaw P` with central gap `g : BoundedSupportGap P` (`g.left < 0 < g.right`),
`(g.right - g.left)^2 ≥ 2 - 2 * D / (√10 - 1)` AND
`(3 / 2) * halfAbsMean P * (g.right - g.left)^2 ≥ max ((√10 - 1) * ρ) (√10 * ρ - γ) - D`. -/
theorem centralGap_sum_sq_ge_panel039 {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (g : BoundedSupportGap P) (hu : g.left < 0) (hv : 0 < g.right) :
    let A := -g.left
    let B := g.right
    let σ := Real.sqrt 10
    let ρ := thirdAbsoluteMoment P
    let γ := thirdSignedMoment P
    let m := halfAbsMean P
    let D := supportGapDefect P
    2 - 2 * D / (σ - 1) ≤ (A + B) ^ 2 ∧
      max ((σ - 1) * ρ) (σ * ρ - γ) - D ≤ (3 / 2 : ℝ) * m * (A + B) ^ 2 := by
  dsimp only
  set A := -g.left
  set B := g.right
  set σ := Real.sqrt 10
  set ρ := thirdAbsoluteMoment P
  set γ := thirdSignedMoment P
  set m := halfAbsMean P
  set D := supportGapDefect P
  have hA : 0 < A := neg_pos.mpr hu
  have hB : 0 < B := hv
  have hσ_gt3 : 3 < σ := by
    have h9 : Real.sqrt 9 = 3 := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [← h9]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hσ1_pos : 0 < σ - 1 := by linarith
  have hm_pos : 0 < m := hP.halfAbsMean_pos
  have hm_le : m ≤ 1 / 2 := by linarith [hP.two_mul_halfAbsMean_le_one]
  have hρ1 : 1 ≤ ρ := hP.one_le_thirdAbsoluteMoment
  have hgap_ae : ∀ᵐ x ∂(P : Measure ℝ), x ≤ -A ∨ B ≤ x := by
    have hg0 : (P : Measure ℝ) (Set.Ioo (-A) B) = 0 := by simpa [A, B] using g.measure_gap
    exact measure_Ioo_eq_zero_iff_ae_le_or_ge.mp hg0
  obtain ⟨hRp, hRn, hTp, hTn, _, _, _, _, _⟩ := hP.central_gap_moment_bounds hA.le hB.le hgap_ae
  have hout := ((boundedSupportGaps P).central_remainder_bounds hP
    (fun i => i.left_lt_right) g hu hv).2
  change supportGapJ P - m * (A + B) ^ 2 ≤
    (centralTPos P B - 2 * B * centralRPos P B) +
      (centralTNeg P A - 2 * A * centralRNeg P A) at hout
  have hdec := hP.central_gap_defect_decomposition A B (supportGapJ P - m * (A + B) ^ 2)
  dsimp only at hdec
  have hJ_split : m * (A + B) ^ 2 + (supportGapJ P - m * (A + B) ^ 2) = supportGapJ P := by ring
  rw [hJ_split] at hdec
  change D = _ at hdec
  have houter_nn : 0 ≤ centralTPos P B + centralTNeg P A - (supportGapJ P - m * (A + B) ^ 2) := by
    have h1 : 0 ≤ 2 * B * centralRPos P B := by positivity
    have h2 : 0 ≤ 2 * A * centralRNeg P A := by positivity
    linarith
  have hsq_nn : 0 ≤ m * (Real.sqrt (σ + 1) * A - Real.sqrt (σ - 1) * B) ^ 2 :=
    mul_nonneg hm_pos.le (sq_nonneg _)
  have hT_le_D : (σ - 1) * (centralTPos P B + centralTNeg P A) ≤ D := by
    have h2 : (σ - 1) * centralTNeg P A ≤ (σ + 1) * centralTNeg P A := by nlinarith
    linarith [hdec]
  have hTsum_eq : centralTPos P B + centralTNeg P A = ρ - m * (A ^ 2 + B ^ 2) := by
    unfold centralTPos centralTNeg
    linarith [posThirdMoment_add_negThirdMoment hP]
  refine ⟨?_, ?_⟩
  · have hT_div : centralTPos P B + centralTNeg P A ≤ D / (σ - 1) :=
      (le_div_iff₀ hσ1_pos).mpr (by linarith)
    have hAB_sq : A ^ 2 + B ^ 2 ≤ (A + B) ^ 2 := by nlinarith
    have hmAB : m * (A ^ 2 + B ^ 2) ≤ m * (A + B) ^ 2 :=
      mul_le_mul_of_nonneg_left hAB_sq hm_pos.le
    have hm_ge : 1 - D / (σ - 1) ≤ m * (A + B) ^ 2 := by linarith
    have hm_half : m * (A + B) ^ 2 ≤ (1 / 2 : ℝ) * (A + B) ^ 2 :=
      mul_le_mul_of_nonneg_right hm_le (sq_nonneg _)
    have hdiv2 : 2 * D / (σ - 1) = 2 * (D / (σ - 1)) := by ring
    linarith
  · have hJ_le : supportGapJ P ≤ ρ + (1 / 2 : ℝ) * m * (A + B) ^ 2 := by
      have h1 : supportGapJ P ≤ ρ + m * ((A + B) ^ 2 - (A ^ 2 + B ^ 2)) := by
        linarith [houter_nn, hTsum_eq]
      have h2 : (A + B) ^ 2 - (A ^ 2 + B ^ 2) ≤ (1 / 2 : ℝ) * (A + B) ^ 2 := by
        nlinarith [sq_nonneg (A - B)]
      have hm2 := mul_le_mul_of_nonneg_left h2 hm_pos.le
      linarith
    have hD_def : D = (3 + σ) * ρ - γ - 3 * supportGapJ P := rfl
    have hgamma_le_rho : γ ≤ ρ := by
      unfold γ ρ thirdSignedMoment thirdAbsoluteMoment
      refine integral_mono hP.integrable_cube hP.integrable_abs_cube fun x => ?_
      have hx : x ^ 3 ≤ |x ^ 3| := le_abs_self (x ^ 3)
      rwa [abs_pow] at hx
    rw [sub_le_iff_le_add, max_le_iff]
    exact ⟨by linarith, by linarith⟩

/-- General central-gap squared-width lower bounds retaining `2 * ρ` in place of `2`:
1. `2 * ρ - 2 * D / (√10 - 1) ≤ (A + B) ^ 2`, and
2. `max ((√10 - 1) * ρ) (√10 * ρ - γ) - D ≤ (3 / 2) * m * (A + B) ^ 2`. -/
theorem centralGap_sum_sq_ge {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (g : BoundedSupportGap P) (hu : g.left < 0) (hv : 0 < g.right) :
    let A := -g.left
    let B := g.right
    let σ := Real.sqrt 10
    let ρ := thirdAbsoluteMoment P
    let γ := thirdSignedMoment P
    let m := halfAbsMean P
    let D := supportGapDefect P
    2 * ρ - 2 * D / (σ - 1) ≤ (A + B) ^ 2 ∧
      max ((σ - 1) * ρ) (σ * ρ - γ) - D ≤ (3 / 2 : ℝ) * m * (A + B) ^ 2 := by
  dsimp only
  set A := -g.left
  set B := g.right
  set σ := Real.sqrt 10
  set ρ := thirdAbsoluteMoment P
  set γ := thirdSignedMoment P
  set m := halfAbsMean P
  set D := supportGapDefect P
  have hA : 0 < A := neg_pos.mpr hu
  have hB : 0 < B := hv
  have hσ_gt3 : 3 < σ := by
    have h9 : Real.sqrt 9 = 3 := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [← h9]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hσ1_pos : 0 < σ - 1 := by linarith
  have hm_pos : 0 < m := hP.halfAbsMean_pos
  have hm_le : m ≤ 1 / 2 := by linarith [hP.two_mul_halfAbsMean_le_one]
  have hgap_ae : ∀ᵐ x ∂(P : Measure ℝ), x ≤ -A ∨ B ≤ x := by
    have hg0 : (P : Measure ℝ) (Set.Ioo (-A) B) = 0 := by simpa [A, B] using g.measure_gap
    exact measure_Ioo_eq_zero_iff_ae_le_or_ge.mp hg0
  obtain ⟨hRp, hRn, hTp, hTn, _, _, _, _, _⟩ := hP.central_gap_moment_bounds hA.le hB.le hgap_ae
  have hout := ((boundedSupportGaps P).central_remainder_bounds hP
    (fun i => i.left_lt_right) g hu hv).2
  change supportGapJ P - m * (A + B) ^ 2 ≤
    (centralTPos P B - 2 * B * centralRPos P B) +
      (centralTNeg P A - 2 * A * centralRNeg P A) at hout
  have hdec := hP.central_gap_defect_decomposition A B (supportGapJ P - m * (A + B) ^ 2)
  dsimp only at hdec
  have hJ_split : m * (A + B) ^ 2 + (supportGapJ P - m * (A + B) ^ 2) = supportGapJ P := by ring
  rw [hJ_split] at hdec
  change D = _ at hdec
  have houter_nn : 0 ≤ centralTPos P B + centralTNeg P A - (supportGapJ P - m * (A + B) ^ 2) := by
    have h1 : 0 ≤ 2 * B * centralRPos P B := by positivity
    have h2 : 0 ≤ 2 * A * centralRNeg P A := by positivity
    linarith
  have hsq_nn : 0 ≤ m * (Real.sqrt (σ + 1) * A - Real.sqrt (σ - 1) * B) ^ 2 :=
    mul_nonneg hm_pos.le (sq_nonneg _)
  have hT_le_D : (σ - 1) * (centralTPos P B + centralTNeg P A) ≤ D := by
    have h2 : (σ - 1) * centralTNeg P A ≤ (σ + 1) * centralTNeg P A := by nlinarith
    linarith [hdec]
  have hTsum_eq : centralTPos P B + centralTNeg P A = ρ - m * (A ^ 2 + B ^ 2) := by
    unfold centralTPos centralTNeg
    linarith [posThirdMoment_add_negThirdMoment hP]
  refine ⟨?_, (centralGap_sum_sq_ge_panel039 hP g hu hv).2⟩
  have hT_div : centralTPos P B + centralTNeg P A ≤ D / (σ - 1) :=
    (le_div_iff₀ hσ1_pos).mpr (by linarith)
  have hAB_sq : A ^ 2 + B ^ 2 ≤ (A + B) ^ 2 := by nlinarith
  have hmAB : m * (A ^ 2 + B ^ 2) ≤ m * (A + B) ^ 2 :=
    mul_le_mul_of_nonneg_left hAB_sq hm_pos.le
  have hm_ge : ρ - D / (σ - 1) ≤ m * (A + B) ^ 2 := by linarith
  have hm_half : m * (A + B) ^ 2 ≤ (1 / 2 : ℝ) * (A + B) ^ 2 :=
    mul_le_mul_of_nonneg_right hm_le (sq_nonneg _)
  have hdiv2 : 2 * D / (σ - 1) = 2 * (D / (σ - 1)) := by ring
  linarith

end BerryEsseen

end


