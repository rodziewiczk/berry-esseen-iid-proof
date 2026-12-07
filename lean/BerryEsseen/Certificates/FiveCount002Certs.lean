module

public import BerryEsseen.Certificates.FiveCount002Helpers
public import BerryEsseen.Probability.TwoPointDefectClassification

/-!
# Soundness of the `n5.count-002` (`panel039`) Subdivision Forest Checker

This module proves that `checkPanel039LeafDI`, `splitBox5Checked`, `checkCountTreeAux`, and
`checkPanel039Forest` (defined in `BerryEsseen.Certificates.FiveCount002Defs`) entail the exact
real Berry–Esseen score bound on `n5.count-002`:
`Real.sqrt 5 / thirdAbsoluteMoment P * (rawSumCDF P 5 H - gaussianCDF (H / Real.sqrt 5)) ≤ scoreCap.toReal`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators

namespace BerryEsseen

/-! ## 1. Box Membership, Canonical Central Inward Coordinate, and Conservation Premise -/

/-- Real membership in a 5D box `b : Box5` for `(p, λ, α, u, a₀)`. -/
def Box5.mem (b : Box5) (p lam α u a0 : ℝ) : Prop :=
  p ∈ Icc b.pL.toReal b.pU.toReal ∧
  lam ∈ Icc b.lamL.toReal b.lamU.toReal ∧
  α ∈ Icc b.alL.toReal b.alU.toReal ∧
  u ∈ Icc b.uL.toReal b.uU.toReal ∧
  a0 ∈ Icc b.a0L.toReal b.a0U.toReal

open Classical in
/-- Canonical normalized negative-side inward displacement `a₀(P) = negNormInward P (-g.left)`
associated with the unique zero-crossing bounded support gap `g` of `P` when `(0 : ℝ) ∉ support P`. -/
def canonicalNegInward (P : ProbabilityMeasure ℝ) : ℝ :=
  if h : ∃ g : BoundedSupportGap P, g.left < 0 ∧ 0 < g.right then
    negNormInward P (-(Classical.choose h).left)
  else 0

/-- Conservation-stage localization premise for `n5.count-002` (`panel039`, `p ∈ [39/100, 2/5]`,
`ρ ∈ [1, 11/10]`):
1. `supp_gap`: no support point in `(-140613 / 1000000, 105981 / 500000)`;
2. `mean_lo`: `91071 / 200000 ≤ halfAbsMean P`;
3. `abs_H_le`: `|H| ≤ 354927 / 200000`;
4. `defect_le`: `supportGapDefect P ≤ min (1199477 / 500000) ((15000 / 4985) * panel039QuadMax H)`. -/
structure Panel039ConservationPremise (P : ProbabilityMeasure ℝ) (H : ℝ) : Prop where
  supp_gap : ∀ y ∈ (P : Measure ℝ).support, y ∉ Ioo (-140613 / 1000000 : ℝ) (105981 / 500000)
  mean_lo : (91071 / 200000 : ℝ) ≤ halfAbsMean P
  abs_H_le : |H| ≤ (354927 / 200000 : ℝ)
  defect_le : supportGapDefect P ≤
    min (1199477 / 500000 : ℝ) ((15000 / 4985 : ℝ) * panel039QuadMax H)

private theorem pt_mem (s : SInt) : (⟨s, s⟩ : DInterval).mem s.toReal := ⟨le_rfl, le_rfl⟩

/-! ## 2. Nonnegative `DInterval` Sign Preservation, `vhI ≤ 1/4`, and `bernoulliDefectSq ≥ 0` -/

def NonnegDI (a : DInterval) : Prop :=
  a.lo.neg = false ∧ a.hi.neg = false

theorem NonnegDI.lo_nonneg {a : DInterval} (ha : NonnegDI a) : 0 ≤ a.lo.toReal := by
  unfold SInt.toReal SInt.toInt
  rw [ha.1]
  simp only [Bool.false_eq_true, ↓reduceIte, Int.cast_natCast]
  positivity

theorem NonnegDI.hi_nonneg {a : DInterval} (ha : NonnegDI a) : 0 ≤ a.hi.toReal := by
  unfold SInt.toReal SInt.toInt
  rw [ha.2]
  simp only [Bool.false_eq_true, ↓reduceIte, Int.cast_natCast]
  positivity

theorem nonnegDI_ofNat (n : Nat) : NonnegDI (DInterval.ofNat n) := ⟨rfl, rfl⟩

theorem nonnegDI_ofURat (q : URat) : NonnegDI (DInterval.ofURat q) := by
  unfold DInterval.ofURat; exact ⟨rfl, rfl⟩

theorem nonnegDI_hullURat (a b : URat) : NonnegDI (DInterval.hullURat a b) := by
  unfold DInterval.hullURat DInterval.ofURat; exact ⟨rfl, rfl⟩

theorem nonnegDI_divNat {a : DInterval} (ha : NonnegDI a) (d : Nat) :
    NonnegDI (DInterval.divNat a d) := by
  unfold DInterval.divNat SInt.fdivNat SInt.cdivNat
  rw [ha.1, ha.2]
  exact ⟨rfl, rfl⟩

private theorem nonnegDI_invPos (a : DInterval) : NonnegDI (DInterval.invPos a) := by
  unfold DInterval.invPos; exact ⟨rfl, rfl⟩

theorem nonnegDI_mul {a b : DInterval} (ha : NonnegDI a) (hb : NonnegDI b) :
    NonnegDI (DInterval.mul a b) := by
  unfold DInterval.mul
  rw [ha.1, ha.2, hb.1, hb.2]
  exact ⟨rfl, rfl⟩

private theorem nonnegDI_sq {a : DInterval} (ha : NonnegDI a) : NonnegDI (DInterval.sq a) := by
  unfold DInterval.sq
  rw [ha.1, ha.2]
  exact ⟨rfl, rfl⟩

private theorem nonnegDI_powAux : ∀ (fuel : Nat) {a : DInterval} (_ : NonnegDI a) (n : Nat),
    NonnegDI (DInterval.powAux fuel a n)
  | 0, _, _, _ => nonnegDI_ofNat 1
  | fuel + 1, a, ha, n => by
    unfold DInterval.powAux
    split_ifs
    · exact nonnegDI_ofNat 1
    · exact ha
    · exact nonnegDI_powAux fuel (nonnegDI_sq ha) (Nat.div n 2)
    · exact nonnegDI_mul (nonnegDI_powAux fuel (nonnegDI_sq ha) (Nat.div n 2)) ha

private theorem nonnegDI_pow {a : DInterval} (ha : NonnegDI a) (n : Nat) :
    NonnegDI (DInterval.pow a n) :=
  nonnegDI_powAux n ha n

private theorem nonnegDI_mulNat (k : Nat) {a : DInterval} (ha : NonnegDI a) :
    NonnegDI (DInterval.mulNat k a) := ⟨ha.1, ha.2⟩

private theorem sint_neg_false_of_pos {s : SInt} (hs : 0 < s.toReal) : s.neg = false := by
  rcases s with ⟨neg, mag⟩
  cases neg
  · rfl
  · exfalso
    unfold SInt.toReal SInt.toInt at hs
    simp only [↓reduceIte, Int.cast_neg, Int.cast_natCast, neg_div] at hs
    have hnn : 0 ≤ (mag : ℝ) / (prawitzGridScale : ℝ) := by positivity
    linarith

private theorem nat_mul_def' (a b : Nat) : Nat.mul a b = a * b := rfl
private theorem nat_add_def' (a b : Nat) : Nat.add a b = a + b := rfl
private theorem nat_sub_def' (a b : Nat) : Nat.sub a b = a - b := rfl
private theorem nat_div_def' (a b : Nat) : Nat.div a b = a / b := rfl

theorem ofURat_hi_lt_one_of_le_two_fifths {q : URat}
    (hq : q.valid = true) (hle : q.toReal ≤ 2 / 5) :
    (DInterval.ofURat q).hi.toReal < 1 := by
  have hd_pos_r : (0 : ℝ) < (q.den : ℝ) := q.den_pos_of_valid hq
  have hd1 : 1 ≤ q.den := Nat.le_of_ble_eq_true hq
  have hmul_r : (q.num : ℝ) * 5 ≤ 2 * (q.den : ℝ) := (div_le_div_iff₀ hd_pos_r (by norm_num)).mp hle
  have hmul_n : q.num * 5 ≤ 2 * q.den := by exact_mod_cast hmul_r
  have hnum_lt : (q.den - 1) + prawitzGridScale * q.num < q.den * prawitzGridScale := by
    unfold prawitzGridScale; omega
  have hdiv_lt : ((q.den - 1) + prawitzGridScale * q.num) / q.den < prawitzGridScale :=
    Nat.div_lt_of_lt_mul hnum_lt
  unfold DInterval.ofURat SInt.toReal SInt.toInt
  simp only [Bool.false_eq_true, ↓reduceIte, nat_mul_def', nat_add_def', nat_sub_def',
    nat_div_def', Int.cast_natCast]
  rw [div_lt_one prawitzGridScale_pos]
  exact_mod_cast hdiv_lt

theorem nonnegDI_one_sub_ofURat {q : URat}
    (hq : q.valid = true) (hle : q.toReal ≤ 2 / 5) :
    NonnegDI (DInterval.sub (DInterval.ofNat 1) (DInterval.ofURat q)) := by
  have hhi_lt : (DInterval.ofURat q).hi.toReal < 1 := ofURat_hi_lt_one_of_le_two_fifths hq hle
  have hlo_m := DInterval.mem_sub (DInterval.mem_ofNat 1) (DInterval.mem_ofURat hq)
  rw [Nat.cast_one] at hlo_m
  set subI := DInterval.sub (DInterval.ofNat 1) (DInterval.ofURat q)
  have hlo_pos : 0 < subI.lo.toReal := by
    have hpos : 0 < 1 - (DInterval.ofURat q).hi.toReal := by linarith
    have heq : subI.lo.toReal = 1 - (DInterval.ofURat q).hi.toReal := by
      change (SInt.add (DInterval.ofNat 1).lo (SInt.negate (DInterval.ofURat q).hi)).toReal = _
      rw [SInt.toReal_add, SInt.toReal_negate, DInterval.toReal_ofNat_lo, Nat.cast_one]
      ring
    rwa [heq]
  have hhi_pos : 0 < subI.hi.toReal := lt_of_lt_of_le (by linarith [q.toReal_nonneg]) hlo_m.2
  exact ⟨sint_neg_false_of_pos hlo_pos, sint_neg_false_of_pos hhi_pos⟩

private theorem binom5MassBoundsDI_lo_nonneg {pl pu : URat}
    (hpl : pl.valid = true) (hpu : pu.valid = true)
    (hpl_le : pl.toReal ≤ 2 / 5) (hpu_le : pu.toReal ≤ 2 / 5) (k : Nat) :
    0 ≤ (binom5MassBoundsDI pl pu k).1.toReal := by
  have hterm : ∀ {q : URat}, q.valid = true → q.toReal ≤ 2 / 5 →
      0 ≤ (binom5TermDI (DInterval.ofURat q) k).lo.toReal := by
    intro q hqv hql
    have hsub_nn := nonnegDI_one_sub_ofURat hqv hql
    have hterm_nn : NonnegDI (binom5TermDI (DInterval.ofURat q) k) :=
      nonnegDI_mulNat _ (nonnegDI_mul (nonnegDI_pow (nonnegDI_ofURat q) k)
        (nonnegDI_pow hsub_nn (5 - k)))
    exact hterm_nn.lo_nonneg
  unfold binom5MassBoundsDI
  dsimp only
  rw [SInt.toReal_min]
  exact le_min (hterm hpl hpl_le) (hterm hpu hpu_le)

theorem pq_mono_below_half {a b : ℝ} (hab : a ≤ b) (hb : b ≤ 1 / 2) :
    a * (1 - a) ≤ b * (1 - b) := by
  have hdiff : b * (1 - b) - a * (1 - a) = (b - a) * (1 - a - b) := by ring
  nlinarith

private theorem ofURat_width_bounds {q : URat} (hq : q.valid = true) :
    q.toReal - 1 / (prawitzGridScale : ℝ) ≤ (DInterval.ofURat q).lo.toReal ∧
      (DInterval.ofURat q).hi.toReal ≤ q.toReal + 1 / (prawitzGridScale : ℝ) := by
  have hd1 : 1 ≤ q.den := Nat.le_of_ble_eq_true hq
  have hd_pos : 0 < q.den := Nat.lt_of_lt_of_le Nat.zero_lt_one hd1
  have hd_r : (0 : ℝ) < (q.den : ℝ) := by exact_mod_cast hd_pos
  have hG_r : (0 : ℝ) < (prawitzGridScale : ℝ) := prawitzGridScale_pos
  have hGd_r : (0 : ℝ) < (prawitzGridScale : ℝ) * (q.den : ℝ) := mul_pos hG_r hd_r
  unfold DInterval.ofURat SInt.toReal SInt.toInt URat.toReal
  simp only [Bool.false_eq_true, ↓reduceIte, nat_mul_def', nat_add_def', nat_sub_def',
    nat_div_def', Int.cast_natCast]
  refine ⟨?_, ?_⟩
  · have hlt_n : prawitzGridScale * q.num < ((prawitzGridScale * q.num) / q.den + 1) * q.den := by
      rw [add_mul, one_mul]
      exact Nat.lt_div_mul_add hd_pos
    have hle_r : (prawitzGridScale : ℝ) * (q.num : ℝ) ≤
        ((((prawitzGridScale * q.num) / q.den : ℕ) : ℝ) + 1) * (q.den : ℝ) := by
      exact_mod_cast hlt_n.le
    rw [show (q.num : ℝ) / (q.den : ℝ) - 1 / (prawitzGridScale : ℝ) =
        ((prawitzGridScale : ℝ) * (q.num : ℝ) - (q.den : ℝ)) /
          ((prawitzGridScale : ℝ) * (q.den : ℝ)) by field_simp [hd_r.ne', hG_r.ne']]
    rw [div_le_div_iff₀ hGd_r hG_r]
    have hm := mul_le_mul_of_nonneg_right hle_r hG_r.le
    linarith [show ((((prawitzGridScale * q.num) / q.den : ℕ) : ℝ) + 1) * (q.den : ℝ) *
        (prawitzGridScale : ℝ) =
      (((prawitzGridScale * q.num) / q.den : ℕ) : ℝ) * ((prawitzGridScale : ℝ) * (q.den : ℝ)) +
        (q.den : ℝ) * (prawitzGridScale : ℝ) by ring]
  · have hle_n : ((q.den - 1 + prawitzGridScale * q.num) / q.den) * q.den ≤
        q.den + prawitzGridScale * q.num :=
      (Nat.div_mul_le_self _ _).trans (by omega)
    have hle_r : ((((q.den - 1 + prawitzGridScale * q.num) / q.den : ℕ) : ℝ)) * (q.den : ℝ) ≤
        (q.den : ℝ) + (prawitzGridScale : ℝ) * (q.num : ℝ) := by
      exact_mod_cast hle_n
    rw [show (q.num : ℝ) / (q.den : ℝ) + 1 / (prawitzGridScale : ℝ) =
        ((q.den : ℝ) + (prawitzGridScale : ℝ) * (q.num : ℝ)) /
          ((prawitzGridScale : ℝ) * (q.den : ℝ)) by field_simp [hd_r.ne', hG_r.ne']; ring]
    rw [div_le_div_iff₀ hG_r hGd_r]
    have hm := mul_le_mul_of_nonneg_right hle_r hG_r.le
    linarith [show ((((q.den - 1 + prawitzGridScale * q.num) / q.den : ℕ) : ℝ)) *
        ((prawitzGridScale : ℝ) * (q.den : ℝ)) =
      ((((q.den - 1 + prawitzGridScale * q.num) / q.den : ℕ) : ℝ)) * (q.den : ℝ) *
        (prawitzGridScale : ℝ) by ring]

private theorem mul_nonnegDI_hi_le {a b : DInterval} (ha : NonnegDI a) (hb : NonnegDI b) :
    (DInterval.mul a b).hi.toReal ≤
      a.hi.toReal * b.hi.toReal + 1 / (prawitzGridScale : ℝ) := by
  have hG_r : (0 : ℝ) < (prawitzGridScale : ℝ) := prawitzGridScale_pos
  have hG_eq : (1152921504606846976 : Nat) = prawitzGridScale := by
    unfold prawitzGridScale; decide
  have hGm1 : (1152921504606846975 : Nat) ≤ prawitzGridScale := by
    unfold prawitzGridScale; decide
  have hsc_n : scaleCeil (a.hi.mag * b.hi.mag) * prawitzGridScale ≤
      a.hi.mag * b.hi.mag + prawitzGridScale := by
    unfold scaleCeil
    rw [hG_eq, nat_add_def', nat_div_def']
    exact (Nat.div_mul_le_self _ _).trans (by omega)
  have hsc_r : (scaleCeil (a.hi.mag * b.hi.mag) : ℝ) * (prawitzGridScale : ℝ) ≤
      (a.hi.mag : ℝ) * (b.hi.mag : ℝ) + (prawitzGridScale : ℝ) := by
    exact_mod_cast hsc_n
  have ha_hi : a.hi.toReal = (a.hi.mag : ℝ) / (prawitzGridScale : ℝ) := by
    unfold SInt.toReal SInt.toInt; rw [ha.2]; simp
  have hb_hi : b.hi.toReal = (b.hi.mag : ℝ) / (prawitzGridScale : ℝ) := by
    unfold SInt.toReal SInt.toInt; rw [hb.2]; simp
  have hmul_hi : (DInterval.mul a b).hi.toReal =
      (scaleCeil (a.hi.mag * b.hi.mag) : ℝ) / (prawitzGridScale : ℝ) := by
    unfold DInterval.mul SInt.toReal SInt.toInt
    rw [ha.1, ha.2, hb.1, hb.2]
    simp
  rw [hmul_hi, ha_hi, hb_hi]
  have hG2_pos : (0 : ℝ) < (prawitzGridScale : ℝ) * (prawitzGridScale : ℝ) := mul_pos hG_r hG_r
  rw [show (a.hi.mag : ℝ) / (prawitzGridScale : ℝ) * ((b.hi.mag : ℝ) / (prawitzGridScale : ℝ)) +
        1 / (prawitzGridScale : ℝ) =
      ((a.hi.mag : ℝ) * (b.hi.mag : ℝ) + (prawitzGridScale : ℝ)) /
        ((prawitzGridScale : ℝ) * (prawitzGridScale : ℝ)) by field_simp [hG_r.ne']]
  rw [div_le_div_iff₀ hG_r hG2_pos]
  have hm := mul_le_mul_of_nonneg_right hsc_r hG_r.le
  linarith [show (scaleCeil (a.hi.mag * b.hi.mag) : ℝ) *
      ((prawitzGridScale : ℝ) * (prawitzGridScale : ℝ)) =
    (scaleCeil (a.hi.mag * b.hi.mag) : ℝ) * (prawitzGridScale : ℝ) *
      (prawitzGridScale : ℝ) by ring]

theorem vhI_hi_le_one_fourth {q : URat} (hq : q.valid = true) (hle : q.toReal ≤ 2 / 5) :
    let puI := DInterval.ofURat q
    let one := DInterval.ofNat 1
    (DInterval.mul puI (DInterval.sub one puI)).hi.toReal ≤ 1 / 4 := by
  dsimp only
  set puI := DInterval.ofURat q
  set one := DInterval.ofNat 1
  set subI := DInterval.sub one puI
  have hpu_nn : NonnegDI puI := nonnegDI_ofURat q
  have hsub_nn : NonnegDI subI := nonnegDI_one_sub_ofURat hq hle
  obtain ⟨hlo, hhi⟩ := ofURat_width_bounds hq
  have hsub_hi : subI.hi.toReal = 1 - puI.lo.toReal := by
    change (SInt.add one.hi (SInt.negate puI.lo)).toReal = _
    rw [SInt.toReal_add, SInt.toReal_negate, DInterval.toReal_ofNat_hi, Nat.cast_one]
    ring
  have hmul_le := mul_nonnegDI_hi_le hpu_nn hsub_nn
  have hG_ge : (1000 : ℝ) ≤ (prawitzGridScale : ℝ) := by
    unfold prawitzGridScale; norm_num
  have hinv_le : 1 / (prawitzGridScale : ℝ) ≤ 1 / 1000 :=
    one_div_le_one_div_of_le (by norm_num) hG_ge
  have hinv_nn : 0 ≤ 1 / (prawitzGridScale : ℝ) := le_of_lt (one_div_pos.mpr prawitzGridScale_pos)
  have hpq : q.toReal * (1 - q.toReal) ≤ 6 / 25 := by
    have := pq_mono_below_half hle (by norm_num)
    linarith
  have hprod : puI.hi.toReal * subI.hi.toReal ≤
      (q.toReal + 1 / 1000) * (1 - q.toReal + 1 / 1000) := by
    refine mul_le_mul (by linarith) (by linarith) hsub_nn.hi_nonneg ?_
    linarith [q.toReal_nonneg]
  nlinarith [q.toReal_nonneg]

private theorem sigma10DI_lo_gt_3162 : (3162 / 1000 : ℝ) < sigma10DI.lo.toReal := by
  have hb : SInt.blt (DInterval.ofURat ⟨3162, 1000⟩).hi sigma10DI.lo = true := by
    prawitz_kernel_rfl
  have hlt := (SInt.blt_iff_toReal_lt _ _).mp hb
  have hm := (DInterval.mem_ofURat (q := ⟨3162, 1000⟩) (by decide)).2
  unfold URat.toReal at hm
  norm_num at hm
  linarith

private theorem bernoulliDefectSq_sigma10Lo_nonneg_of_le_two_fifths {p : ℝ}
    (hp0 : 0 ≤ p) (hp25 : p ≤ 2 / 5) :
    0 ≤ bernoulliDefectSq sigma10DI.lo.toReal p := by
  set σ := sigma10DI.lo.toReal
  have hσ_lo : (3162 / 1000 : ℝ) < σ := sigma10DI_lo_gt_3162
  have hσ_hi : σ ≤ Real.sqrt 10 := mem_sigma10DI.1
  have hσ2_le : σ ^ 2 ≤ 10 := by
    have h10 : (Real.sqrt 10) ^ 2 = 10 := Real.sq_sqrt (by norm_num)
    nlinarith [Real.sqrt_nonneg 10]
  have hσ2_ge : (3162 / 1000 : ℝ) ^ 2 ≤ σ ^ 2 := by nlinarith
  have hlin : (2 * σ + 6) * p - (σ + 2) ≤ -1 / 5 := by nlinarith
  have hsq_ge : (1 / 25 : ℝ) ≤ ((2 * σ + 6) * p - (σ + 2)) ^ 2 := by nlinarith
  have hQ_pos : 0 ≤ (2 * σ + 6) * p ^ 2 - (2 * σ + 4) * p + (σ - 1) := by
    have hid : (2 * σ + 6) * ((2 * σ + 6) * p ^ 2 - (2 * σ + 4) * p + (σ - 1)) =
        ((2 * σ + 6) * p - (σ + 2)) ^ 2 - (10 - σ ^ 2) := by ring
    nlinarith
  have hfac : bernoulliDefectSq σ p =
      p * (1 - p) * ((2 * σ + 6) * p ^ 2 - (2 * σ + 4) * p + (σ - 1)) := by
    unfold bernoulliDefectSq; ring
  rw [hfac]
  exact mul_nonneg (mul_nonneg hp0 (by linarith)) hQ_pos

/-! ## 3. Canonical Central Gap and Conservation Consequences -/

theorem panel039_canonical_inward_props {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {H : ℝ} (hcons : Panel039ConservationPremise P H) :
    ∃ (g : BoundedSupportGap P),
      g.left < 0 ∧ 0 < g.right ∧
      canonicalNegInward P = negNormInward P (-g.left) ∧
      0 ≤ canonicalNegInward P ∧
      0 ≤ posNormInward P g.right ∧
      canonicalNegInward P ≤ (P (Ioi (0 : ℝ)) : ℝ) - (140613 / 1000000 : ℝ) * signScaleH P ∧
      posNormInward P g.right ≤ (1 - (P (Ioi (0 : ℝ)) : ℝ)) - (105981 / 500000 : ℝ) * signScaleH P ∧
      canonicalNegInward P + posNormInward P g.right = 1 - (-g.left + g.right) * signScaleH P ∧
      (∀ᵐ u ∂Mixture.negativeSignNoise P, u ≤ canonicalNegInward P) ∧
      (∀ᵐ u ∂Mixture.positiveSignNoise P, -posNormInward P g.right ≤ u) ∧
      (∀ {σ : ℝ}, 1 ≤ σ → σ ≤ Real.sqrt 10 →
        let p := (P (Ioi (0 : ℝ)) : ℝ)
        let q := 1 - p
        let v := p * q
        let s0 := ∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P
        let s1 := ∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P
        let a0 := canonicalNegInward P
        let a1 := posNormInward P g.right
        bernoulliDefectSq σ p + 6 * v * inwardConcaveF a0 a1 +
            q * ((3 * p * (σ + 3) - (σ + 7) * a0) * s0 + (σ + 1) * s0 ^ 2 / a0) +
            p * ((3 * q * (σ + 1) - (σ + 5) * a1) * s1 + (σ - 1) * s1 ^ 2 / a1) ≤
          supportGapDefect P * (signScaleH P) ^ 3) ∧
      (∀ {σ : ℝ}, σ ≤ Real.sqrt 10 →
        let p := (P (Ioi (0 : ℝ)) : ℝ)
        let q := 1 - p
        let v := p * q
        let s0 := ∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P
        let s1 := ∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P
        let m0 := ∫ x : ℝ, x ^ 3 ∂Mixture.negativeSignNoise P
        let m1 := ∫ x : ℝ, x ^ 3 ∂Mixture.positiveSignNoise P
        let a0 := canonicalNegInward P
        let a1 := posNormInward P g.right
        bernoulliDefectSq σ p + 6 * v * inwardConcaveF a0 a1 +
            q * s0 * (3 * p * (σ + 3) - 6 * a0) +
            p * s1 * (3 * q * (σ + 1) - 6 * a1) -
            (σ + 1) * q * m0 + (σ - 1) * p * m1 ≤
          supportGapDefect P * (signScaleH P) ^ 3) := by
  have hzero : (0 : ℝ) ∉ (P : Measure ℝ).support := fun hz =>
    hcons.supp_gap 0 hz ⟨by norm_num, by norm_num⟩
  obtain ⟨g, hg, huniq⟩ := hP.existsUnique_boundedSupportGap_at_zero hzero
  have hex : ∃ g' : BoundedSupportGap P, g'.left < 0 ∧ 0 < g'.right := ⟨g, hg⟩
  have hcanon : canonicalNegInward P = negNormInward P (-g.left) := by
    unfold canonicalNegInward
    split
    · next hex' =>
      exact congrArg (fun g' => negNormInward P (-g'.left)) (huniq _ (Classical.choose_spec hex'))
    · next hne => exact False.elim (hne hex)
  obtain ⟨_, _, ha0_nn, ha1_nn, _, hB0, hB1, _, _⟩ :=
    hP.supportGapDefect_ge_joint_and_simultaneous g hg.1 hg.2
  set p := (P (Ioi (0 : ℝ)) : ℝ)
  set h := signScaleH P
  have hh_pos : 0 < h := signScaleH_pos hP
  have hd_pos : 0 < Mixture.signGap P := Mixture.signGap_pos hP
  have ha0_eq : negNormInward P (-g.left) = p - (-g.left) * h := by
    dsimp [h, p]
    unfold negNormInward negCentralInward negSignMeanMag signScaleH
    field_simp [hd_pos.ne']
  have ha1_eq : posNormInward P g.right = (1 - p) - g.right * h := by
    dsimp [h, p]
    unfold posNormInward posCentralInward posSignMeanMag signScaleH
    field_simp [hd_pos.ne']
  have hgL_le : g.left ≤ -140613 / 1000000 := by
    by_contra hlt
    exact hcons.supp_gap g.left g.left_mem ⟨not_le.mp hlt, hg.1.trans (by norm_num)⟩
  have hgR_ge : (105981 / 500000 : ℝ) ≤ g.right := by
    by_contra hgt
    exact hcons.supp_gap g.right g.right_mem ⟨(by norm_num : (-140613 / 1000000 : ℝ) < 0).trans hg.2, not_le.mp hgt⟩
  have ha0_le_p : negNormInward P (-g.left) ≤ p := by
    rw [ha0_eq]; nlinarith [hg.1, hh_pos]
  have ha1_le_q : posNormInward P g.right ≤ 1 - p := by
    rw [ha1_eq]; nlinarith [hg.2, hh_pos]
  have hA_rec : (p - negNormInward P (-g.left)) / h = -g.left := by
    rw [ha0_eq]; field_simp [hh_pos.ne']; ring
  have hB_rec : (1 - p - posNormInward P g.right) / h = g.right := by
    rw [ha1_eq]; field_simp [hh_pos.ne']; ring
  set J_o := supportGapJ P - halfAbsMean P * (-g.left + g.right) ^ 2
  have hJo_raw := ((boundedSupportGaps P).central_remainder_bounds hP
    (fun i => i.left_lt_right) g hg.1 hg.2).2
  change J_o ≤ (centralTPos P g.right - 2 * g.right * centralRPos P g.right) +
    (centralTNeg P (-g.left) - 2 * (-g.left) * centralRNeg P (-g.left)) at hJo_raw
  have hJo_for_hp :
      J_o ≤ (centralTPos P ((1 - p - posNormInward P g.right) / h) -
              2 * ((1 - p - posNormInward P g.right) / h) *
                centralRPos P ((1 - p - posNormInward P g.right) / h)) +
            (centralTNeg P ((p - negNormInward P (-g.left)) / h) -
              2 * ((p - negNormInward P (-g.left)) / h) *
                centralRNeg P ((p - negNormInward P (-g.left)) / h)) := by
    rwa [hA_rec, hB_rec]
  have hD_id :
      (3 + Real.sqrt 10) * thirdAbsoluteMoment P - thirdSignedMoment P -
        3 * (halfAbsMean P * ((p - negNormInward P (-g.left)) / h +
          (1 - p - posNormInward P g.right) / h) ^ 2 + J_o) =
        supportGapDefect P := by
    rw [hA_rec, hB_rec]
    dsimp [J_o]
    unfold supportGapDefect GapFamily.defect supportGapJ
    ring
  refine ⟨g, hg.1, hg.2, hcanon, ?_, ha1_nn, ?_, ?_, ?_, ?_, hB1, ?_, ?_⟩
  · rwa [hcanon]
  · rw [hcanon, ha0_eq]
    have : (140613 / 1000000 : ℝ) * h ≤ (-g.left) * h :=
      mul_le_mul_of_nonneg_right (by linarith) hh_pos.le
    linarith
  · rw [ha1_eq]
    have : (105981 / 500000 : ℝ) * h ≤ g.right * h :=
      mul_le_mul_of_nonneg_right hgR_ge hh_pos.le
    linarith
  · rw [hcanon, ha0_eq, ha1_eq]; ring
  · rwa [hcanon]
  · intro σ hσ1 hσ
    dsimp only
    rw [hcanon]
    have hsh := physical_defect_sharp_scalar hP ha0_le_p ha1_le_q hB0 hB1 hJo_for_hp hσ1 hσ
    dsimp only at hsh
    rwa [hD_id] at hsh
  · intro σ hσ
    dsimp only
    rw [hcanon]
    have hhp := physical_defect_halfplane hP ha0_le_p ha1_le_q hB0 hB1 hJo_for_hp hσ
    dsimp only at hhp
    rwa [hD_id] at hhp

/-! ## 4. Monotonicity of `v / √(v + s)`, Box Validity, and Bounded Sign-Noise Moments -/

theorem v_div_sqrt_v_add_s_mono {v1 v2 s1 s2 : ℝ}
    (hv1 : 0 ≤ v1) (hv : v1 ≤ v2) (hs2_nn : 0 ≤ s2) (hs : s2 ≤ s1)
    (hden2 : 0 < v2 + s2) (hden1 : 0 < v1 + s1) :
    v1 / Real.sqrt (v1 + s1) ≤ v2 / Real.sqrt (v2 + s2) := by
  have hs1_nn : 0 ≤ s1 := hs2_nn.trans hs
  have hs1_le : v1 / Real.sqrt (v1 + s1) ≤ v2 / Real.sqrt (v2 + s1) := by
    have hden21 : 0 < v2 + s1 := by linarith
    have hsr1 : 0 < Real.sqrt (v1 + s1) := Real.sqrt_pos.mpr hden1
    have hsr21 : 0 < Real.sqrt (v2 + s1) := Real.sqrt_pos.mpr hden21
    rw [div_le_div_iff₀ hsr1 hsr21]
    suffices hsq : (v1 * Real.sqrt (v2 + s1)) ^ 2 ≤ (v2 * Real.sqrt (v1 + s1)) ^ 2 by
      nlinarith [sq_nonneg (v2 * Real.sqrt (v1 + s1) - v1 * Real.sqrt (v2 + s1)),
                 mul_nonneg hv1 hsr21.le, mul_nonneg (hv1.trans hv) hsr1.le]
    rw [mul_pow, mul_pow, Real.sq_sqrt hden21.le, Real.sq_sqrt hden1.le]
    have hv2 : 0 ≤ v2 := hv1.trans hv
    have hid : v2 ^ 2 * (v1 + s1) - v1 ^ 2 * (v2 + s1) =
        (v2 - v1) * (v1 * v2 + (v1 + v2) * s1) := by ring
    have hprod : 0 ≤ (v2 - v1) * (v1 * v2 + (v1 + v2) * s1) :=
      mul_nonneg (by linarith) (by positivity)
    linarith
  exact hs1_le.trans (div_le_div_of_nonneg_left (hv1.trans hv) (Real.sqrt_pos.mpr hden2)
    (Real.sqrt_le_sqrt (by linarith)))

theorem box5_valid_props {b : Box5} (hv : b.valid = true) :
    b.pL.pos = true ∧ b.pL.valid = true ∧ b.pU.valid = true ∧
    b.pL.toReal ≤ b.pU.toReal ∧ b.pU.toReal ≤ 2 / 5 ∧
    b.lamL.valid = true ∧ b.lamU.valid = true ∧ b.lamL.toReal ≤ b.lamU.toReal ∧
    b.alL.valid = true ∧ b.alU.valid = true ∧
    0 ≤ b.alL.toReal ∧ b.alL.toReal ≤ b.alU.toReal ∧ b.alU.toReal ≤ 1 ∧
    b.uL.valid = true ∧ b.uU.valid = true ∧
    (-1 / 2 : ℝ) ≤ b.uL.toReal ∧ b.uL.toReal ≤ b.uU.toReal ∧ b.uU.toReal ≤ 1 / 2 ∧
    b.a0L.valid = true ∧ b.a0U.valid = true ∧ b.a0L.toReal ≤ b.a0U.toReal := by
  unfold Box5.valid at hv
  simp only [Bool.and_eq_true] at hv
  rcases hv with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hpLp, hpUv⟩, hpLU⟩, hpU25⟩, hlamLv⟩, hlamUv⟩, hlamLU⟩,
    halLv⟩, halUv⟩, halLU⟩, halU1⟩, huLv⟩, huUv⟩, huL_ge⟩, huLU⟩, huU_le⟩, ha0Lv⟩, ha0Uv⟩, ha0LU⟩
  have hpLv : b.pL.valid = true := URat.valid_of_pos hpLp
  refine ⟨hpLp, hpLv, hpUv,
    URat.toReal_le_of_leVal hpLv hpUv hpLU,
    (URat.toReal_le_of_leVal hpUv rfl hpU25).trans_eq (by unfold URat.toReal; norm_num),
    hlamLv, hlamUv, URat.toReal_le_of_leVal hlamLv hlamUv hlamLU,
    halLv, halUv, b.alL.toReal_nonneg,
    URat.toReal_le_of_leVal halLv halUv halLU,
    (URat.toReal_le_of_leVal halUv rfl halU1).trans_eq (by unfold URat.toReal; norm_num),
    huLv, huUv,
    (by unfold SRat.toReal; norm_num : (-1 / 2 : ℝ) = (⟨true, 1, 2⟩ : SRat).toReal).trans_le
      (SRat.toReal_le_of_leVal rfl huLv huL_ge),
    SRat.toReal_le_of_leVal huLv huUv huLU,
    (SRat.toReal_le_of_leVal huUv rfl huU_le).trans_eq
      (by unfold SRat.toReal; norm_num),
    ha0Lv, ha0Uv, URat.toReal_le_of_leVal ha0Lv ha0Uv ha0LU⟩

theorem bounded_centered_measure_moments (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hmean : (∫ x : ℝ, x ∂ν) = 0) {L R : ℝ} (hL : 0 ≤ L) (hR : 0 ≤ R)
    (hbdd : ∀ᵐ x ∂ν, -L ≤ x ∧ x ≤ R) :
    let w := ∫ x : ℝ, x ^ 2 ∂ν
    let m3 := ∫ x : ℝ, x ^ 3 ∂ν
    let m4 := ∫ x : ℝ, x ^ 4 ∂ν
    w ≤ L * R ∧
    (L = 0 → w = 0 ∧ m3 = 0) ∧
    (0 < L → w ^ 2 / L - L * w ≤ m3) ∧
    (R = 0 → w = 0 ∧ m3 = 0) ∧
    (0 < R → m3 ≤ R * w - w ^ 2 / R) ∧
    (R = 0 → w = 0 ∧ -m3 = 0) ∧
    (0 < R → w ^ 2 / R - R * w ≤ -m3) ∧
    (L = 0 → w = 0 ∧ -m3 = 0) ∧
    (0 < L → -m3 ≤ L * w - w ^ 2 / L) ∧
    m4 ≤ (R - L) * m3 + L * R * w := by
  dsimp only
  obtain ⟨hp_int, hw_LR, hL0_w, hcub_lo, hR0_w, hcub_hi, hquart⟩ :=
    centered_bounded_moments (T := fun x : ℝ => x) measurable_id hmean hL hR hbdd
  have hmean_neg : (∫ x : ℝ, (-x) ∂ν) = 0 := by rw [integral_neg, hmean, neg_zero]
  have hbdd_neg : ∀ᵐ x ∂ν, -R ≤ -x ∧ -x ≤ L := by
    filter_upwards [hbdd] with x hx; exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
  obtain ⟨_, _, _, hncub_lo, _, hncub_hi, _⟩ :=
    centered_bounded_moments (T := fun x : ℝ => -x) measurable_neg hmean_neg hR hL hbdd_neg
  have hsq_neg : (∫ x : ℝ, (-x) ^ 2 ∂ν) = ∫ x : ℝ, x ^ 2 ∂ν := by simp
  have hcube_neg : (∫ x : ℝ, (-x) ^ 3 ∂ν) = -∫ x : ℝ, x ^ 3 ∂ν := by
    have : (fun x : ℝ => (-x) ^ 3) = fun x : ℝ => -(x ^ 3) := by funext x; ring
    rw [this, integral_neg]
  rw [hsq_neg, hcube_neg] at hncub_lo hncub_hi
  have hm3_zero_of_w0 : (∫ x : ℝ, x ^ 2 ∂ν) = 0 → (∫ x : ℝ, x ^ 3 ∂ν) = 0 := by
    intro hw0
    have hae2 := (integral_eq_zero_iff_of_nonneg_ae
      (Filter.Eventually.of_forall fun x => sq_nonneg x) (hp_int 2)).mp hw0
    have hae3 : (fun x : ℝ => x ^ 3) =ᵐ[ν] fun _ : ℝ => (0 : ℝ) := by
      filter_upwards [hae2] with x hx
      have hx0 : x = 0 := sq_eq_zero_iff.mp hx
      simp [hx0]
    rw [integral_congr_ae hae3, integral_const, probReal_univ, smul_zero]
  refine ⟨hw_LR,
    fun h0 => ⟨hL0_w h0, hm3_zero_of_w0 (hL0_w h0)⟩, hcub_lo,
    fun h0 => ⟨hR0_w h0, hm3_zero_of_w0 (hR0_w h0)⟩, hcub_hi,
    fun h0 => ⟨hR0_w h0, by simp [hm3_zero_of_w0 (hR0_w h0)]⟩, hncub_lo,
    fun h0 => ⟨hL0_w h0, by simp [hm3_zero_of_w0 (hL0_w h0)]⟩, hncub_hi,
    hquart⟩

/-! ## 5. Modular Sub-Lemmas for `checkPanel039LeafDI_sound` -/

theorem bernsteinExpansion4_le_of_forall_le {b : Fin 5 → ℝ} {M : ℝ}
    (hb : ∀ i : Fin 5, b i ≤ M) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (∑ i : Fin 5, b i * bernsteinBasis 4 i.val t) ≤ M := by
  calc
    (∑ i : Fin 5, b i * bernsteinBasis 4 i.val t)
      ≤ ∑ i : Fin 5, M * bernsteinBasis 4 i.val t :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hb i) (bernsteinBasis_nonneg 4 i ht)
    _ = M * ∑ i : Fin 5, bernsteinBasis 4 i.val t := (Finset.mul_sum _ _ _).symm
    _ = M * 1 := by rw [sum_bernsteinBasis]
    _ = M := mul_one M

private theorem leaf_emptyMean_absurd {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {H : ℝ} (hcons : Panel039ConservationPremise P H)
    (hm_hi : halfAbsMean P ≤ 61663 / 125000)
    {vlI vhI sI : DInterval} {vL vU : ℝ}
    (hvl_nn : NonnegDI vlI) (hvh_nn : NonnegDI vhI) (_hs_nn : NonnegDI sI)
    (hvlI : vlI.mem vL) (hvhI : vhI.mem vU)
    (hv_ord : vL ≤ (P (Ioi (0 : ℝ)) : ℝ) * (1 - (P (Ioi (0 : ℝ)) : ℝ)) ∧
      (P (Ioi (0 : ℝ)) : ℝ) * (1 - (P (Ioi (0 : ℝ)) : ℝ)) ≤ vU)
    (hsI : sI.mem (Mixture.signNoiseBudget P))
    (hbr : (match DInterval.sqrtChecked (DInterval.add ⟨vhI.lo, vhI.lo⟩ ⟨sI.lo, sI.lo⟩),
                  DInterval.sqrtChecked (DInterval.add ⟨vlI.hi, vlI.hi⟩ ⟨sI.hi, sI.hi⟩) with
            | some denMh, some denMl =>
              if denMh.posGuard && denMl.posGuard then
                let mhS := (DInterval.divPos ⟨vhI.hi, vhI.hi⟩ denMh).hi
                let mlS := (DInterval.divPos ⟨vlI.lo, vlI.lo⟩ denMl).lo
                SInt.blt mhS (DInterval.ofURat ⟨91071, 200000⟩).lo ||
                SInt.blt (DInterval.ofURat ⟨61663, 125000⟩).hi mlS
              else false
            | _, _ => false) = true) : False := by
  set p := (P (Ioi (0 : ℝ)) : ℝ)
  set v := p * (1 - p)
  set s := Mixture.signNoiseBudget P
  have hw : (P (Ioi (0 : ℝ))ᶜ : ℝ) + p = 1 := by
    dsimp [p]; exact_mod_cast Mixture.partition_masses_add P (Ioi 0) measurableSet_Ioi
  have hvs_eq : v + s = Mixture.signTotalVariance P := by
    unfold Mixture.signTotalVariance; dsimp [v, p, s]; rw [show (P (Ioi (0 : ℝ))ᶜ : ℝ) = 1 - p by linarith]
  have hv_pos : 0 < v + s := by rw [hvs_eq]; exact Mixture.signTotalVariance_pos hP
  have hs_real_nn : 0 ≤ s := Mixture.signNoiseBudget_nonneg P
  have hv_real_nn : 0 ≤ v := hvl_nn.lo_nonneg.trans (hvlI.1.trans hv_ord.1)
  have hm_eq : halfAbsMean P = v / Real.sqrt (v + s) := by
    rw [(halfAbsMean_eq_pq_div_signScaleH hP).1, signScaleH_eq_sqrt_totalVariance hP, hvs_eq]
  cases hd1 : DInterval.sqrtChecked (DInterval.add ⟨vhI.lo, vhI.lo⟩ ⟨sI.lo, sI.lo⟩) with
  | none => rw [hd1] at hbr; simp at hbr
  | some denMh =>
    rw [hd1] at hbr
    cases hd2 : DInterval.sqrtChecked (DInterval.add ⟨vlI.hi, vlI.hi⟩ ⟨sI.hi, sI.hi⟩) with
    | none => rw [hd2] at hbr; simp at hbr
    | some denMl =>
      rw [hd2] at hbr; dsimp only at hbr
      by_cases hpg : (denMh.posGuard && denMl.posGuard) = true
      · simp only [hpg, ↓reduceIte, Bool.or_eq_true] at hbr
        simp only [Bool.and_eq_true] at hpg
        have hd1_m := DInterval.mem_sqrtChecked hd1 (DInterval.mem_add (pt_mem vhI.lo) (pt_mem sI.lo))
        have hd2_m := DInterval.mem_sqrtChecked hd2 (DInterval.mem_add (pt_mem vlI.hi) (pt_mem sI.hi))
        have hd1_pos : 0 < Real.sqrt (vhI.lo.toReal + sI.lo.toReal) :=
          lt_of_lt_of_le ((DInterval.posGuard_iff denMh).mp hpg.1) hd1_m.1
        rcases hbr with hlo_br | hhi_br
        · have hm_ub : halfAbsMean P ≤ (DInterval.divPos ⟨vhI.hi, vhI.hi⟩ denMh).hi.toReal := by
            rw [hm_eq]
            have hstep1 : v / Real.sqrt (v + s) ≤ vU / Real.sqrt (vU + s) :=
              v_div_sqrt_v_add_s_mono hv_real_nn hv_ord.2 hs_real_nn le_rfl
                (by linarith [hv_pos, hv_ord.2]) hv_pos
            have hstep2 : vU / Real.sqrt (vU + s) ≤ vhI.hi.toReal / Real.sqrt (vU + s) :=
              div_le_div_of_nonneg_right hvhI.2 (Real.sqrt_nonneg _)
            have hstep3 : vhI.hi.toReal / Real.sqrt (vU + s) ≤
                vhI.hi.toReal / Real.sqrt (vhI.lo.toReal + sI.lo.toReal) :=
              div_le_div_of_nonneg_left hvh_nn.hi_nonneg hd1_pos
                (Real.sqrt_le_sqrt (add_le_add hvhI.1 hsI.1))
            exact (hstep1.trans (hstep2.trans hstep3)).trans
              (DInterval.mem_divPos hpg.1 (pt_mem vhI.hi) hd1_m).2
          have hlt := (SInt.blt_iff_toReal_lt _ _).mp hlo_br
          have h91 := (DInterval.mem_ofURat (q := ⟨91071, 200000⟩) (by decide)).1
          unfold URat.toReal at h91; norm_num at h91
          linarith [hcons.mean_lo]
        · have hm_lb : (DInterval.divPos ⟨vlI.lo, vlI.lo⟩ denMl).lo.toReal ≤ halfAbsMean P := by
            rw [hm_eq]
            rcases eq_or_lt_of_le hvl_nn.lo_nonneg with hvl0 | hvl_pos
            · have hm := (DInterval.mem_divPos hpg.2 (pt_mem vlI.lo) hd2_m).1
              rw [← hvl0, zero_div] at hm
              exact hm.trans (div_nonneg hv_real_nn (Real.sqrt_nonneg _))
            · have hvL_pos : 0 < vL + s := by linarith [hvlI.1]
              have hstep0 := (DInterval.mem_divPos hpg.2 (pt_mem vlI.lo) hd2_m).1
              have hstep1 : vlI.lo.toReal / Real.sqrt (vlI.hi.toReal + sI.hi.toReal) ≤
                  vlI.lo.toReal / Real.sqrt (vL + s) :=
                div_le_div_of_nonneg_left hvl_nn.lo_nonneg (Real.sqrt_pos.mpr hvL_pos)
                  (Real.sqrt_le_sqrt (add_le_add hvlI.2 hsI.2))
              have hstep2 : vlI.lo.toReal / Real.sqrt (vL + s) ≤ vL / Real.sqrt (vL + s) :=
                div_le_div_of_nonneg_right hvlI.1 (Real.sqrt_nonneg _)
              have hstep3 : vL / Real.sqrt (vL + s) ≤ v / Real.sqrt (v + s) :=
                v_div_sqrt_v_add_s_mono (hvl_pos.le.trans hvlI.1) hv_ord.1 hs_real_nn le_rfl
                  hv_pos hvL_pos
              exact hstep0.trans (hstep1.trans (hstep2.trans hstep3))
          have hlt := (SInt.blt_iff_toReal_lt _ _).mp hhi_br
          have h61 := (DInterval.mem_ofURat (q := ⟨61663, 125000⟩) (by decide)).2
          unfold URat.toReal at h61; norm_num at h61
          linarith [hm_hi]
      · simp [hpg] at hbr

private theorem leaf_phase_and_gap_sound {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {H : ℝ} (hcons : Panel039ConservationPremise P H)
    (hsupp : ∀ᵐ x ∂(P : Measure ℝ), x ∈ Icc (-17 / 10 : ℝ) (11 / 5))
    (hm_hi : halfAbsMean P ≤ 61663 / 125000)
    (hγ_hi : thirdSignedMoment P ≤ 523583 / 1000000)
    {g : BoundedSupportGap P} (hgL : g.left < 0) (hgR : 0 < g.right)
    {k : Nat} {u : ℝ}
    (hku : 5 * (P (Ioi (0 : ℝ)) : ℝ) + signScaleH P * H = (k : ℝ) + u)
    {plI puI pI vlI vhI sI ulI uhI srLoD srHiD : DInterval}
    {dCapS : SInt} {gapD : DInterval}
    (hplI : plI.lo.toReal ≤ (P (Ioi (0 : ℝ)) : ℝ))
    (hpuI : (P (Ioi (0 : ℝ)) : ℝ) ≤ puI.hi.toReal)
    (hpI : pI.mem (P (Ioi (0 : ℝ)) : ℝ))
    (hvl : vlI.lo.toReal ≤ (P (Ioi (0 : ℝ)) : ℝ) * (1 - (P (Ioi (0 : ℝ)) : ℝ)))
    (hvh : (P (Ioi (0 : ℝ)) : ℝ) * (1 - (P (Ioi (0 : ℝ)) : ℝ)) ≤ vhI.hi.toReal)
    (hsI : sI.mem (Mixture.signNoiseBudget P))
    (hu_m : (⟨ulI.lo, uhI.hi⟩ : DInterval).mem u)
    (hsrL : DInterval.sqrtChecked (DInterval.add ⟨vlI.lo, vlI.lo⟩ ⟨sI.lo, sI.lo⟩) = some srLoD)
    (hsrH : DInterval.sqrtChecked (DInterval.add ⟨vhI.hi, vhI.hi⟩ ⟨sI.hi, sI.hi⟩) = some srHiD)
    (hsr_pg : (⟨srLoD.lo, srHiD.hi⟩ : DInterval).posGuard = true)
    (_hh_ord : SInt.ble (SInt.max
      (DInterval.divPos (DInterval.sub (DInterval.add (DInterval.ofNat k) ⟨ulI.lo, uhI.hi⟩)
        (DInterval.mulNat 5 pI)) ⟨srLoD.lo, srHiD.hi⟩).lo
      (SInt.negate (DInterval.ofURat ⟨354927, 200000⟩).hi))
      (SInt.min
        (DInterval.divPos (DInterval.sub (DInterval.add (DInterval.ofNat k) ⟨ulI.lo, uhI.hi⟩)
          (DInterval.mulNat 5 pI)) ⟨srLoD.lo, srHiD.hi⟩).hi
        (DInterval.ofURat ⟨354927, 200000⟩).hi) = true)
    (hdCap : quadraticCapPanel039DI ⟨SInt.max
      (DInterval.divPos (DInterval.sub (DInterval.add (DInterval.ofNat k) ⟨ulI.lo, uhI.hi⟩)
        (DInterval.mulNat 5 pI)) ⟨srLoD.lo, srHiD.hi⟩).lo
      (SInt.negate (DInterval.ofURat ⟨354927, 200000⟩).hi),
      SInt.min
        (DInterval.divPos (DInterval.sub (DInterval.add (DInterval.ofNat k) ⟨ulI.lo, uhI.hi⟩)
          (DInterval.mulNat 5 pI)) ⟨srLoD.lo, srHiD.hi⟩).hi
        (DInterval.ofURat ⟨354927, 200000⟩).hi⟩ = some dCapS)
    (hpg_sub : (DInterval.sub ⟨sigma10DI.lo, sigma10DI.lo⟩ (DInterval.ofNat 1)).posGuard = true)
    (hpg_mu3 : (DInterval.mulNat 3 (DInterval.ofURat ⟨61663, 125000⟩)).posGuard = true)
    (hgap : DInterval.sqrtChecked
      ⟨SInt.max SInt.zero
        (SInt.max
          (DInterval.sub (DInterval.ofNat 2)
            (DInterval.divPos (DInterval.mulNat 2 ⟨dCapS, dCapS⟩)
              (DInterval.sub ⟨sigma10DI.lo, sigma10DI.lo⟩ (DInterval.ofNat 1)))).lo
          (if SInt.blt SInt.zero
                (SInt.sub
                  (SInt.max
                    (DInterval.sub ⟨sigma10DI.lo, sigma10DI.lo⟩ (DInterval.ofNat 1)).lo
                    (DInterval.sub ⟨sigma10DI.lo, sigma10DI.lo⟩
                      (DInterval.ofURat ⟨523583, 1000000⟩)).lo) dCapS) then
            (DInterval.divPos
              (DInterval.mulNat 2
                ⟨SInt.sub
                  (SInt.max
                    (DInterval.sub ⟨sigma10DI.lo, sigma10DI.lo⟩ (DInterval.ofNat 1)).lo
                    (DInterval.sub ⟨sigma10DI.lo, sigma10DI.lo⟩
                      (DInterval.ofURat ⟨523583, 1000000⟩)).lo) dCapS,
                 SInt.sub
                  (SInt.max
                    (DInterval.sub ⟨sigma10DI.lo, sigma10DI.lo⟩ (DInterval.ofNat 1)).lo
                    (DInterval.sub ⟨sigma10DI.lo, sigma10DI.lo⟩
                      (DInterval.ofURat ⟨523583, 1000000⟩)).lo) dCapS⟩)
              (DInterval.mulNat 3 (DInterval.ofURat ⟨61663, 125000⟩))).lo
           else SInt.zero)),
       SInt.max SInt.zero
        (SInt.max
          (DInterval.sub (DInterval.ofNat 2)
            (DInterval.divPos (DInterval.mulNat 2 ⟨dCapS, dCapS⟩)
              (DInterval.sub ⟨sigma10DI.lo, sigma10DI.lo⟩ (DInterval.ofNat 1)))).lo
          (if SInt.blt SInt.zero
                (SInt.sub
                  (SInt.max
                    (DInterval.sub ⟨sigma10DI.lo, sigma10DI.lo⟩ (DInterval.ofNat 1)).lo
                    (DInterval.sub ⟨sigma10DI.lo, sigma10DI.lo⟩
                      (DInterval.ofURat ⟨523583, 1000000⟩)).lo) dCapS) then
            (DInterval.divPos
              (DInterval.mulNat 2
                ⟨SInt.sub
                  (SInt.max
                    (DInterval.sub ⟨sigma10DI.lo, sigma10DI.lo⟩ (DInterval.ofNat 1)).lo
                    (DInterval.sub ⟨sigma10DI.lo, sigma10DI.lo⟩
                      (DInterval.ofURat ⟨523583, 1000000⟩)).lo) dCapS,
                 SInt.sub
                  (SInt.max
                    (DInterval.sub ⟨sigma10DI.lo, sigma10DI.lo⟩ (DInterval.ofNat 1)).lo
                    (DInterval.sub ⟨sigma10DI.lo, sigma10DI.lo⟩
                      (DInterval.ofURat ⟨523583, 1000000⟩)).lo) dCapS⟩)
              (DInterval.mulNat 3 (DInterval.ofURat ⟨61663, 125000⟩))).lo
           else SInt.zero))⟩ = some gapD) :
    let sr : DInterval := ⟨srLoD.lo, srHiD.hi⟩
    let o0S := (DInterval.sub (DInterval.mul (DInterval.ofURat ⟨17, 10⟩) ⟨srHiD.hi, srHiD.hi⟩)
      ⟨plI.lo, plI.lo⟩).hi
    let o1S := (DInterval.sub (DInterval.mul (DInterval.ofURat ⟨11, 5⟩) ⟨srHiD.hi, srHiD.hi⟩)
      (DInterval.sub (DInterval.ofNat 1) ⟨puI.hi, puI.hi⟩)).hi
    let dS := (DInterval.sub (DInterval.ofNat 1)
      (DInterval.mul ⟨gapD.lo, gapD.lo⟩ ⟨srLoD.lo, srLoD.lo⟩)).hi
    sr.mem (signScaleH P) ∧
    supportGapDefect P ≤ dCapS.toReal ∧
    (∀ᵐ x ∂Mixture.negativeSignNoise P, -o0S.toReal ≤ x) ∧
    (∀ᵐ x ∂Mixture.positiveSignNoise P, x ≤ o1S.toReal) ∧
    1 - (-g.left + g.right) * signScaleH P ≤ dS.toReal := by
  dsimp only
  set p := (P (Ioi (0 : ℝ)) : ℝ)
  set h := signScaleH P
  have hh_pos : 0 < h := signScaleH_pos hP
  have hw : (P (Ioi (0 : ℝ))ᶜ : ℝ) + p = 1 := by
    dsimp [p]; exact_mod_cast Mixture.partition_masses_add P (Ioi 0) measurableSet_Ioi
  have hh_eq : h = Real.sqrt (p * (1 - p) + Mixture.signNoiseBudget P) := by
    dsimp [h]
    rw [signScaleH_eq_sqrt_totalVariance hP]
    unfold Mixture.signTotalVariance
    rw [show (P (Ioi (0 : ℝ))ᶜ : ℝ) = 1 - p by linarith]
  have hsrL_m := DInterval.mem_sqrtChecked hsrL (DInterval.mem_add (pt_mem vlI.lo) (pt_mem sI.lo))
  have hsrH_m := DInterval.mem_sqrtChecked hsrH (DInterval.mem_add (pt_mem vhI.hi) (pt_mem sI.hi))
  have hsr_m : (⟨srLoD.lo, srHiD.hi⟩ : DInterval).mem h := by
    rw [hh_eq]
    exact ⟨hsrL_m.1.trans (Real.sqrt_le_sqrt (by linarith [hsI.1])),
           (Real.sqrt_le_sqrt (by linarith [hsI.2])).trans hsrH_m.2⟩
  have hH_eq : H = ((k : ℝ) + u - 5 * p) / h := by
    field_simp [hh_pos.ne']; linarith [hku]
  have hhRaw_m : (DInterval.divPos
      (DInterval.sub (DInterval.add (DInterval.ofNat k) ⟨ulI.lo, uhI.hi⟩) (DInterval.mulNat 5 pI))
      ⟨srLoD.lo, srHiD.hi⟩).mem H := by
    rw [hH_eq]
    exact DInterval.mem_divPos hsr_pg
      (DInterval.mem_sub (DInterval.mem_add (DInterval.mem_ofNat k) hu_m)
        (DInterval.mem_mulNat 5 hpI)) hsr_m
  set hMaxHi := (DInterval.ofURat ⟨354927, 200000⟩).hi
  have hhMax_ge : |H| ≤ hMaxHi.toReal := by
    have hm := (DInterval.mem_ofURat (q := ⟨354927, 200000⟩) (by decide)).2
    unfold URat.toReal at hm; norm_num at hm
    exact hcons.abs_H_le.trans hm
  have hH_box : (⟨SInt.max
      (DInterval.divPos (DInterval.sub (DInterval.add (DInterval.ofNat k) ⟨ulI.lo, uhI.hi⟩)
        (DInterval.mulNat 5 pI)) ⟨srLoD.lo, srHiD.hi⟩).lo
      (SInt.negate hMaxHi),
      SInt.min
        (DInterval.divPos (DInterval.sub (DInterval.add (DInterval.ofNat k) ⟨ulI.lo, uhI.hi⟩)
          (DInterval.mulNat 5 pI)) ⟨srLoD.lo, srHiD.hi⟩).hi
        hMaxHi⟩ : DInterval).mem H := by
    obtain ⟨habs1, habs2⟩ := abs_le.mp hhMax_ge
    constructor
    · dsimp; rw [SInt.toReal_max, SInt.toReal_negate]; exact max_le hhRaw_m.1 habs1
    · dsimp; rw [SInt.toReal_min]; exact le_min hhRaw_m.2 habs2
  have hdCap_ge := quadraticCapPanel039DI_sound hH_box hdCap
  have hD_le : supportGapDefect P ≤ dCapS.toReal := hcons.defect_le.trans hdCap_ge
  have hD_nn : 0 ≤ supportGapDefect P := hP.supportGapDefect_nonneg
  -- Outward sign-noise bounds:
  set o0S := (DInterval.sub (DInterval.mul (DInterval.ofURat ⟨17, 10⟩) ⟨srHiD.hi, srHiD.hi⟩)
    ⟨plI.lo, plI.lo⟩).hi
  set o1S := (DInterval.sub (DInterval.mul (DInterval.ofURat ⟨11, 5⟩) ⟨srHiD.hi, srHiD.hi⟩)
    (DInterval.sub (DInterval.ofNat 1) ⟨puI.hi, puI.hi⟩)).hi
  have ho0_ge : h * (17 / 10 : ℝ) - p ≤ o0S.toReal := by
    have hm := DInterval.mem_sub
      (DInterval.mem_mul (DInterval.mem_ofURat (q := ⟨17, 10⟩) (by decide)) (pt_mem srHiD.hi))
      (pt_mem plI.lo)
    have h17 : (⟨17, 10⟩ : URat).toReal = 17 / 10 := by unfold URat.toReal; norm_num
    rw [h17] at hm
    nlinarith [hm.2, hsr_m.2, hplI]
  have ho1_ge : h * (11 / 5 : ℝ) - (1 - p) ≤ o1S.toReal := by
    have hm := DInterval.mem_sub
      (DInterval.mem_mul (DInterval.mem_ofURat (q := ⟨11, 5⟩) (by decide)) (pt_mem srHiD.hi))
      (DInterval.mem_sub (DInterval.mem_ofNat 1) (pt_mem puI.hi))
    have h11 : (⟨11, 5⟩ : URat).toReal = 11 / 5 := by unfold URat.toReal; norm_num
    rw [h11, Nat.cast_one] at hm
    nlinarith [hm.2, hsr_m.2, hpuI]
  have hsupp' : ∀ᵐ x ∂(P : Measure ℝ), x ∈ Icc (-(17 / 10 : ℝ)) (11 / 5) := by
    convert hsupp using 3; norm_num
  obtain ⟨hOut0, hOut1⟩ := signNoise_outward_bounds_of_ae_Icc hP hsupp' ho0_ge ho1_ge
  -- Central gap width lower bound:
  obtain ⟨hsq1_real, hsq2_real⟩ := centralGap_sum_sq_ge_panel039 hP g hgL hgR
  set ssLo : DInterval := ⟨sigma10DI.lo, sigma10DI.lo⟩
  set ssSub1 := DInterval.sub ssLo (DInterval.ofNat 1)
  have hss1_m : ssSub1.mem (sigma10DI.lo.toReal - 1) := by
    simpa [ssSub1, ssLo] using DInterval.mem_sub (pt_mem sigma10DI.lo) (DInterval.mem_ofNat 1)
  have hσ_lo1 : 0 < sigma10DI.lo.toReal - 1 := by linarith [sigma10DI_lo_gt_one]
  have hσ_le : sigma10DI.lo.toReal ≤ Real.sqrt 10 := mem_sigma10DI.1
  have hsq1_le : (DInterval.sub (DInterval.ofNat 2)
      (DInterval.divPos (DInterval.mulNat 2 ⟨dCapS, dCapS⟩) ssSub1)).lo.toReal ≤
      (-g.left + g.right) ^ 2 := by
    have hm := DInterval.mem_sub (DInterval.mem_ofNat 2)
      (DInterval.mem_divPos hpg_sub (DInterval.mem_mulNat 2 (pt_mem dCapS)) hss1_m)
    have hdiv_ge : 2 * supportGapDefect P / (Real.sqrt 10 - 1) ≤
        2 * dCapS.toReal / (sigma10DI.lo.toReal - 1) :=
      (div_le_div_of_nonneg_left (by positivity) hσ_lo1 (by linarith)).trans
        (div_le_div_of_nonneg_right (by linarith) hσ_lo1.le)
    linarith [hm.1, hsq1_real]
  set priceLo := SInt.sub
    (SInt.max ssSub1.lo (DInterval.sub ssLo (DInterval.ofURat ⟨523583, 1000000⟩)).lo) dCapS
  have hprice_le : priceLo.toReal ≤ (3 / 2 : ℝ) * halfAbsMean P * (-g.left + g.right) ^ 2 := by
    have hgh_m := DInterval.mem_sub (pt_mem sigma10DI.lo)
      (DInterval.mem_ofURat (q := ⟨523583, 1000000⟩) (by decide))
    have hgh_eq : (⟨523583, 1000000⟩ : URat).toReal = 523583 / 1000000 := by
      unfold URat.toReal; norm_num
    rw [hgh_eq] at hgh_m
    have hρ1 : 1 ≤ thirdAbsoluteMoment P := hP.one_le_thirdAbsoluteMoment
    have hmax_le : (SInt.max ssSub1.lo
        (DInterval.sub ssLo (DInterval.ofURat ⟨523583, 1000000⟩)).lo).toReal ≤
        max ((Real.sqrt 10 - 1) * thirdAbsoluteMoment P)
            (Real.sqrt 10 * thirdAbsoluteMoment P - thirdSignedMoment P) := by
      rw [SInt.toReal_max]
      refine max_le_max ?_ ?_
      · have : sigma10DI.lo.toReal - 1 ≤ (Real.sqrt 10 - 1) * thirdAbsoluteMoment P := by
          nlinarith [hσ_le, hρ1]
        linarith [hss1_m.1]
      · have : sigma10DI.lo.toReal - 523583 / 1000000 ≤
            Real.sqrt 10 * thirdAbsoluteMoment P - thirdSignedMoment P := by
          nlinarith [hσ_le, hρ1, hγ_hi, Real.sqrt_nonneg 10]
        linarith [hgh_m.1]
    dsimp [priceLo]
    rw [SInt.toReal_sub]
    linarith [hmax_le, hD_le, hsq2_real]
  set sq2 := if SInt.blt SInt.zero priceLo then
      (DInterval.divPos (DInterval.mulNat 2 ⟨priceLo, priceLo⟩)
        (DInterval.mulNat 3 (DInterval.ofURat ⟨61663, 125000⟩))).lo
    else SInt.zero
  have hsq2_le : sq2.toReal ≤ (-g.left + g.right) ^ 2 := by
    dsimp [sq2]
    split_ifs with hp_pos
    · have hp_gt0 : 0 < priceLo.toReal := by
        have := (SInt.blt_iff_toReal_lt SInt.zero priceLo).mp hp_pos
        rwa [SInt.toReal_zero] at this
      have hmu_m := DInterval.mem_mulNat 3 (DInterval.mem_ofURat (q := ⟨61663, 125000⟩) (by decide))
      have hmu_eq : ((3 : ℕ) : ℝ) * (⟨61663, 125000⟩ : URat).toReal = 3 * (61663 / 125000 : ℝ) := by
        unfold URat.toReal; norm_num
      rw [hmu_eq] at hmu_m
      have hm_div := DInterval.mem_divPos hpg_mu3 (DInterval.mem_mulNat 2 (pt_mem priceLo)) hmu_m
      rw [Nat.cast_ofNat] at hm_div
      have hm_pos : 0 < halfAbsMean P := hP.halfAbsMean_pos
      have h1 : 2 * priceLo.toReal / (3 * (61663 / 125000 : ℝ)) ≤
          2 * priceLo.toReal / (3 * halfAbsMean P) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith [hm_hi])
      have h2 : 2 * priceLo.toReal / (3 * halfAbsMean P) ≤ (-g.left + g.right) ^ 2 := by
        rw [div_le_iff₀ (by positivity)]
        linarith [hprice_le]
      exact hm_div.1.trans (h1.trans h2)
    · rw [SInt.toReal_zero]; exact sq_nonneg _
  set sqLo := SInt.max SInt.zero
    (SInt.max (DInterval.sub (DInterval.ofNat 2)
      (DInterval.divPos (DInterval.mulNat 2 ⟨dCapS, dCapS⟩) ssSub1)).lo sq2)
  have hsqLo_le : 0 ≤ sqLo.toReal ∧ sqLo.toReal ≤ (-g.left + g.right) ^ 2 := by
    dsimp [sqLo]; rw [SInt.toReal_max, SInt.toReal_max, SInt.toReal_zero]
    exact ⟨le_max_left _ _, max_le (sq_nonneg _) (max_le hsq1_le hsq2_le)⟩
  have hgap_m := DInterval.mem_sqrtChecked hgap (pt_mem sqLo)
  have hgap_le : gapD.lo.toReal ≤ -g.left + g.right := by
    have h1 := hgap_m.1.trans (Real.sqrt_le_sqrt hsqLo_le.2)
    rwa [Real.sqrt_sq (by linarith : 0 ≤ -g.left + g.right)] at h1
  have hsrLo_pos : 0 < srLoD.lo.toReal := (DInterval.posGuard_iff ⟨srLoD.lo, srHiD.hi⟩).mp hsr_pg
  have hdS_ge : 1 - (-g.left + g.right) * h ≤
      (DInterval.sub (DInterval.ofNat 1)
        (DInterval.mul ⟨gapD.lo, gapD.lo⟩ ⟨srLoD.lo, srLoD.lo⟩)).hi.toReal := by
    have hm := DInterval.mem_sub (DInterval.mem_ofNat 1)
      (DInterval.mem_mul (pt_mem gapD.lo) (pt_mem srLoD.lo))
    rw [Nat.cast_one] at hm
    have hprod_le : gapD.lo.toReal * srLoD.lo.toReal ≤ (-g.left + g.right) * h := by
      rcases le_or_gt 0 gapD.lo.toReal with hg0 | hgneg
      · exact mul_le_mul hgap_le hsr_m.1 hsrLo_pos.le (by linarith)
      · exact (mul_nonpos_of_nonpos_of_nonneg hgneg.le hsrLo_pos.le).trans
          (mul_nonneg (by linarith) hh_pos.le)
    linarith [hm.2]
  exact ⟨hsr_m, hD_le, hOut0, hOut1, hdS_ge⟩

private theorem leaf_inward_and_s01_sound {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {a0 a1 : ℝ} {dS o0S o1S : SInt}
    (ha0_nn : 0 ≤ a0) (ha1_nn : 0 ≤ a1)
    (ha0_sign : a0 ≤ (P (Ioi (0 : ℝ)) : ℝ) - (140613 / 1000000 : ℝ) * signScaleH P)
    (ha1_sign : a1 ≤ (1 - (P (Ioi (0 : ℝ)) : ℝ)) - (105981 / 500000 : ℝ) * signScaleH P)
    (ha_sum : a0 + a1 ≤ dS.toReal)
    (hB0_in : ∀ᵐ x ∂Mixture.negativeSignNoise P, x ≤ a0)
    (hB1_in : ∀ᵐ x ∂Mixture.positiveSignNoise P, -a1 ≤ x)
    (hOut0 : ∀ᵐ x ∂Mixture.negativeSignNoise P, -o0S.toReal ≤ x)
    (hOut1 : ∀ᵐ x ∂Mixture.positiveSignNoise P, x ≤ o1S.toReal)
    (hsharp : ∀ {σ : ℝ}, 1 ≤ σ → σ ≤ Real.sqrt 10 →
      bernoulliDefectSq σ (P (Ioi (0 : ℝ)) : ℝ) +
        6 * ((P (Ioi (0 : ℝ)) : ℝ) * (1 - (P (Ioi (0 : ℝ)) : ℝ))) * inwardConcaveF a0 a1 +
        (1 - (P (Ioi (0 : ℝ)) : ℝ)) *
          ((3 * (P (Ioi (0 : ℝ)) : ℝ) * (σ + 3) - (σ + 7) * a0) *
            (∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P) +
            (σ + 1) * (∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P) ^ 2 / a0) +
        (P (Ioi (0 : ℝ)) : ℝ) *
          ((3 * (1 - (P (Ioi (0 : ℝ)) : ℝ)) * (σ + 1) - (σ + 5) * a1) *
            (∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P) +
            (σ - 1) * (∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P) ^ 2 / a1) ≤
      supportGapDefect P * (signScaleH P) ^ 3)
    {b : Box5} {plI puI pI vlI vhI sI alphaI : DInterval}
    {srLoS dCapS a0S a1S : SInt} {α : ℝ}
    (ha0_box : a0 ∈ Icc b.a0L.toReal b.a0U.toReal)
    (ha0Lv : b.a0L.valid = true) (ha0Uv : b.a0U.valid = true)
    (hp_pos : 0 < (P (Ioi (0 : ℝ)) : ℝ)) (hq_pos : 0 < 1 - (P (Ioi (0 : ℝ)) : ℝ))
    (hpI_box : (P (Ioi (0 : ℝ)) : ℝ) ∈ Icc plI.lo.toReal puI.hi.toReal)
    (hpu_lt1 : puI.hi.toReal ≤ 1)
    (hpI : pI.mem (P (Ioi (0 : ℝ)) : ℝ))
    (hvl : vlI.lo.toReal ≤ (P (Ioi (0 : ℝ)) : ℝ) * (1 - (P (Ioi (0 : ℝ)) : ℝ)))
    (hvh : (P (Ioi (0 : ℝ)) : ℝ) * (1 - (P (Ioi (0 : ℝ)) : ℝ)) ≤ vhI.hi.toReal)
    (hsI : sI.mem (Mixture.signNoiseBudget P))
    (halphaI : alphaI.mem α)
    (hα0 : (1 - (P (Ioi (0 : ℝ)) : ℝ)) * (∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P) =
      (1 - α) * Mixture.signNoiseBudget P)
    (hα1 : (P (Ioi (0 : ℝ)) : ℝ) * (∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P) =
      α * Mixture.signNoiseBudget P)
    (_hsrLo_pos : 0 < srLoS.toReal) (hsrLo_le : srLoS.toReal ≤ signScaleH P)
    (ho0_pg : (⟨o0S, o0S⟩ : DInterval).posGuard = true)
    (ho1_pg : (⟨o1S, o1S⟩ : DInterval).posGuard = true)
    (hpI_pg : pI.posGuard = true)
    (hosp_pg : (DInterval.sub (DInterval.ofNat 1) pI).posGuard = true)
    (hdDef_le : supportGapDefect P ≤ dCapS.toReal)
    {cuts : List (Bool × SInt)}
    (hcuts :
      let one := DInterval.ofNat 1
      let o0 : DInterval := ⟨o0S, o0S⟩
      let o1 : DInterval := ⟨o1S, o1S⟩
      let oneSubP := DInterval.sub one pI
      let s0Init := DInterval.divPos (DInterval.mul sI (DInterval.sub one alphaI)) oneSubP
      let s1Init := DInterval.divPos (DInterval.mul sI alphaI) pI
      let sign0S := (DInterval.sub ⟨puI.hi, puI.hi⟩
        (DInterval.mul (DInterval.ofURat ⟨140613, 1000000⟩) ⟨srLoS, srLoS⟩)).hi
      let sign1S := (DInterval.sub (DInterval.sub one ⟨plI.lo, plI.lo⟩)
        (DInterval.mul (DInterval.ofURat ⟨105981, 500000⟩) ⟨srLoS, srLoS⟩)).hi
      let a0lS := SInt.max (DInterval.ofURat b.a0L).lo (DInterval.divPos ⟨s0Init.lo, s0Init.lo⟩ o0).lo
      let l1S := (DInterval.divPos ⟨s1Init.lo, s1Init.lo⟩ o1).lo
      let a0hS := SInt.min (SInt.min (DInterval.ofURat b.a0U).hi (SInt.sub dS l1S)) sign0S
      let a1InitS := SInt.min (SInt.sub dS a0lS) sign1S
      let s0Hi1 := SInt.min s0Init.hi (DInterval.mul o0 ⟨a0hS, a0hS⟩).hi
      let s1Hi1 := SInt.min s1Init.hi (DInterval.mul o1 ⟨SInt.sub dS a0lS, SInt.sub dS a0lS⟩).hi
      let s0Mid : DInterval := ⟨s0Init.lo, s0Hi1⟩
      let s1Mid : DInterval := ⟨s1Init.lo, s1Hi1⟩
      applySharpCutsDI plI puI vlI vhI sI s0Mid s1Mid a0lS l1S dS dCapS a0hS a1InitS cuts =
        some (a0S, a1S))
    (hs0_nn_b : SInt.ble SInt.zero
      (DInterval.divPos (DInterval.mul sI (DInterval.sub (DInterval.ofNat 1) alphaI))
        (DInterval.sub (DInterval.ofNat 1) pI)).lo = true)
    (hs1_nn_b : SInt.ble SInt.zero (DInterval.divPos (DInterval.mul sI alphaI) pI).lo = true) :
    let one := DInterval.ofNat 1
    let o0 : DInterval := ⟨o0S, o0S⟩
    let o1 : DInterval := ⟨o1S, o1S⟩
    let oneSubP := DInterval.sub one pI
    let s0Init := DInterval.divPos (DInterval.mul sI (DInterval.sub one alphaI)) oneSubP
    let s1Init := DInterval.divPos (DInterval.mul sI alphaI) pI
    let a0lS := SInt.max (DInterval.ofURat b.a0L).lo (DInterval.divPos ⟨s0Init.lo, s0Init.lo⟩ o0).lo
    let l1S := (DInterval.divPos ⟨s1Init.lo, s1Init.lo⟩ o1).lo
    let sign0S := (DInterval.sub ⟨puI.hi, puI.hi⟩
      (DInterval.mul (DInterval.ofURat ⟨140613, 1000000⟩) ⟨srLoS, srLoS⟩)).hi
    let a0hS := SInt.min (SInt.min (DInterval.ofURat b.a0U).hi (SInt.sub dS l1S)) sign0S
    let s0Hi1 := SInt.min s0Init.hi (DInterval.mul o0 ⟨a0hS, a0hS⟩).hi
    let s1Hi1 := SInt.min s1Init.hi (DInterval.mul o1 ⟨SInt.sub dS a0lS, SInt.sub dS a0lS⟩).hi
    let s0 : DInterval := ⟨s0Init.lo, SInt.min s0Hi1 (DInterval.mul o0 ⟨a0S, a0S⟩).hi⟩
    let s1 : DInterval := ⟨s1Init.lo, SInt.min s1Hi1 (DInterval.mul o1 ⟨a1S, a1S⟩).hi⟩
    a0 ∈ Icc a0lS.toReal a0S.toReal ∧
    a1 ∈ Icc l1S.toReal a1S.toReal ∧
    s0.mem (∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P) ∧
    s1.mem (∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P) := by
  dsimp only at hcuts ⊢
  set p := (P (Ioi (0 : ℝ)) : ℝ)
  set s := Mixture.signNoiseBudget P
  set s0_r := ∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P
  set s1_r := ∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P
  set one := DInterval.ofNat 1
  set o0 : DInterval := ⟨o0S, o0S⟩
  set o1 : DInterval := ⟨o1S, o1S⟩
  set oneSubP := DInterval.sub one pI
  set s0Init := DInterval.divPos (DInterval.mul sI (DInterval.sub one alphaI)) oneSubP
  set s1Init := DInterval.divPos (DInterval.mul sI alphaI) pI
  have ho0_pos : 0 < o0S.toReal := (DInterval.posGuard_iff o0).mp ho0_pg
  have ho1_pos : 0 < o1S.toReal := (DInterval.posGuard_iff o1).mp ho1_pg
  have hs0_eq_div : s0_r = s * (1 - α) / (1 - p) := by field_simp [hq_pos.ne']; linarith [hα0]
  have hs1_eq_div : s1_r = s * α / p := by field_simp [hp_pos.ne']; linarith [hα1]
  have hs0Init_m : s0Init.mem s0_r := by
    rw [hs0_eq_div]
    exact DInterval.mem_divPos hosp_pg
      (DInterval.mem_mul hsI (by simpa [one] using DInterval.mem_sub (DInterval.mem_ofNat 1) halphaI))
      (by simpa [oneSubP, one] using DInterval.mem_sub (DInterval.mem_ofNat 1) hpI)
  have hs1Init_m : s1Init.mem s1_r := by
    rw [hs1_eq_div]
    exact DInterval.mem_divPos hpI_pg (DInterval.mem_mul hsI halphaI) hpI
  have hbdd0 : ∀ᵐ x ∂Mixture.negativeSignNoise P, -o0S.toReal ≤ x ∧ x ≤ a0 := by
    filter_upwards [hOut0, hB0_in] with x h1 h2; exact ⟨h1, h2⟩
  have hbdd1 : ∀ᵐ x ∂Mixture.positiveSignNoise P, -a1 ≤ x ∧ x ≤ o1S.toReal := by
    filter_upwards [hB1_in, hOut1] with x h1 h2; exact ⟨h1, h2⟩
  obtain ⟨hs0_LR, _, _, ha0_z, _, _, _, _, _, _⟩ :=
    bounded_centered_measure_moments _ (Mixture.signNoises_centered hP).1 ho0_pos.le ha0_nn hbdd0
  obtain ⟨hs1_LR, ha1_z, _, _, _, _, _, _, _, _⟩ :=
    bounded_centered_measure_moments _ (Mixture.signNoises_centered hP).2 ha1_nn ho1_pos.le hbdd1
  set a0lS := SInt.max (DInterval.ofURat b.a0L).lo (DInterval.divPos ⟨s0Init.lo, s0Init.lo⟩ o0).lo
  set l1S := (DInterval.divPos ⟨s1Init.lo, s1Init.lo⟩ o1).lo
  have ha0l_le : a0lS.toReal ≤ a0 := by
    dsimp [a0lS]; rw [SInt.toReal_max]
    refine max_le ((DInterval.mem_ofURat ha0Lv).1.trans ha0_box.1) ?_
    have hm := DInterval.mem_divPos ho0_pg (pt_mem s0Init.lo) (pt_mem o0S)
    have hdiv : s0Init.lo.toReal / o0S.toReal ≤ a0 := by
      rw [div_le_iff₀ ho0_pos]; linarith [hs0Init_m.1, hs0_LR]
    exact hm.1.trans hdiv
  have hl1_le : l1S.toReal ≤ a1 := by
    have hm := DInterval.mem_divPos ho1_pg (pt_mem s1Init.lo) (pt_mem o1S)
    have hdiv : s1Init.lo.toReal / o1S.toReal ≤ a1 := by
      rw [div_le_iff₀ ho1_pos]; linarith [hs1Init_m.1, hs1_LR]
    exact hm.1.trans hdiv
  set sign0S := (DInterval.sub ⟨puI.hi, puI.hi⟩
    (DInterval.mul (DInterval.ofURat ⟨140613, 1000000⟩) ⟨srLoS, srLoS⟩)).hi
  set sign1S := (DInterval.sub (DInterval.sub one ⟨plI.lo, plI.lo⟩)
    (DInterval.mul (DInterval.ofURat ⟨105981, 500000⟩) ⟨srLoS, srLoS⟩)).hi
  have hsign0 : a0 ≤ sign0S.toReal := by
    have hm := DInterval.mem_sub (pt_mem puI.hi)
      (DInterval.mem_mul (DInterval.mem_ofURat (q := ⟨140613, 1000000⟩) (by decide)) (pt_mem srLoS))
    have hc : (⟨140613, 1000000⟩ : URat).toReal = 140613 / 1000000 := by unfold URat.toReal; norm_num
    rw [hc] at hm
    nlinarith [hm.2, ha0_sign, hpI_box.2, hsrLo_le]
  have hsign1 : a1 ≤ sign1S.toReal := by
    have hm := DInterval.mem_sub (DInterval.mem_sub (DInterval.mem_ofNat 1) (pt_mem plI.lo))
      (DInterval.mem_mul (DInterval.mem_ofURat (q := ⟨105981, 500000⟩) (by decide)) (pt_mem srLoS))
    have hc : (⟨105981, 500000⟩ : URat).toReal = 105981 / 500000 := by unfold URat.toReal; norm_num
    rw [hc, Nat.cast_one] at hm
    nlinarith [hm.2, ha1_sign, hpI_box.1, hsrLo_le]
  set a0hS := SInt.min (SInt.min (DInterval.ofURat b.a0U).hi (SInt.sub dS l1S)) sign0S
  set a1InitS := SInt.min (SInt.sub dS a0lS) sign1S
  have ha0_cur : a0 ∈ Icc a0lS.toReal a0hS.toReal := by
    refine ⟨ha0l_le, ?_⟩
    dsimp [a0hS]; rw [SInt.toReal_min, SInt.toReal_min, SInt.toReal_sub]
    exact le_min (le_min (ha0_box.2.trans (DInterval.mem_ofURat ha0Uv).2)
      (by linarith [ha_sum, hl1_le])) hsign0
  have ha1_cur : a1 ∈ Icc l1S.toReal a1InitS.toReal := by
    refine ⟨hl1_le, ?_⟩
    dsimp [a1InitS]; rw [SInt.toReal_min, SInt.toReal_sub]
    exact le_min (by linarith [ha_sum, ha0l_le]) hsign1
  set s0Hi1 := SInt.min s0Init.hi (DInterval.mul o0 ⟨a0hS, a0hS⟩).hi
  set s1Hi1 := SInt.min s1Init.hi (DInterval.mul o1 ⟨SInt.sub dS a0lS, SInt.sub dS a0lS⟩).hi
  have hs0Mid_m : (⟨s0Init.lo, s0Hi1⟩ : DInterval).mem s0_r := by
    refine ⟨hs0Init_m.1, ?_⟩
    dsimp [s0Hi1]; rw [SInt.toReal_min]
    refine le_min hs0Init_m.2 ?_
    have hm := DInterval.mem_mul (pt_mem o0S) (pt_mem a0hS)
    exact hs0_LR.trans ((mul_le_mul_of_nonneg_left ha0_cur.2 ho0_pos.le).trans hm.2)
  have hs1Mid_m : (⟨s1Init.lo, s1Hi1⟩ : DInterval).mem s1_r := by
    refine ⟨hs1Init_m.1, ?_⟩
    dsimp [s1Hi1]; rw [SInt.toReal_min]
    refine le_min hs1Init_m.2 ?_
    have hm := DInterval.mem_mul (pt_mem o1S) (pt_mem (SInt.sub dS a0lS))
    rw [SInt.toReal_sub] at hm
    have h1 : s1_r ≤ o1S.toReal * (dS.toReal - a0lS.toReal) := by
      have : a1 ≤ dS.toReal - a0lS.toReal := by linarith [ha_sum, ha0l_le]
      nlinarith [hs1_LR, ho1_pos]
    exact h1.trans hm.2
  have hs0_nn : 0 ≤ s0Init.lo.toReal := by
    have hb := (SInt.ble_iff_toReal_le SInt.zero s0Init.lo).mp hs0_nn_b; rwa [SInt.toReal_zero] at hb
  have hs1_nn : 0 ≤ s1Init.lo.toReal := by
    have hb := (SInt.ble_iff_toReal_le SInt.zero s1Init.lo).mp hs1_nn_b; rwa [SInt.toReal_zero] at hb
  have hh2_eq : (signScaleH P) ^ 2 = p * (1 - p) + s := by
    have hw : (P (Ioi (0 : ℝ))ᶜ : ℝ) + p = 1 := by
      dsimp [p]; exact_mod_cast Mixture.partition_masses_add P (Ioi 0) measurableSet_Ioi
    rw [signScaleH_sq_eq hP]
    unfold Mixture.signTotalVariance
    rw [show (P (Ioi (0 : ℝ))ᶜ : ℝ) = 1 - p by linarith]
  obtain ⟨ha0_out, ha1_out⟩ := applySharpCutsDI_sound hcuts hpI_box hpu_lt1 hvl hvh hsI.2
    hs0_nn hs0Mid_m.1 hs1_nn hs1Mid_m.1
    (fun h0 => (ha0_z h0).1) (fun h0 => (ha1_z h0).1)
    (signScaleH_pos hP) hh2_eq hP.supportGapDefect_nonneg hdDef_le
    ha0_cur ha1_cur ha_sum hsharp
  refine ⟨ha0_out, ha1_out, ⟨hs0Mid_m.1, ?_⟩, ⟨hs1Mid_m.1, ?_⟩⟩
  · dsimp; rw [SInt.toReal_min]
    refine le_min hs0Mid_m.2 ?_
    have hm := DInterval.mem_mul (pt_mem o0S) (pt_mem a0S)
    exact hs0_LR.trans ((mul_le_mul_of_nonneg_left ha0_out.2 ho0_pos.le).trans hm.2)
  · dsimp; rw [SInt.toReal_min]
    refine le_min hs1Mid_m.2 ?_
    have hm := DInterval.mem_mul (pt_mem o1S) (pt_mem a1S)
    have h1 : s1_r ≤ o1S.toReal * a1S.toReal := by nlinarith [hs1_LR, ha1_out.2, ho1_pos]
    exact h1.trans hm.2

theorem leaf_rhoLo_sound {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {plI puI vlI vhI sI s0 s1 h3HiD : DInterval} {a0S a1S c0S c1S : SInt}
    {a0 a1 o0_r o1_r : ℝ}
    (hpI_box : (P (Ioi (0 : ℝ)) : ℝ) ∈ Icc plI.lo.toReal puI.hi.toReal)
    (hvl_nn : 0 ≤ vlI.lo.toReal)
    (hvl : vlI.lo.toReal ≤ (P (Ioi (0 : ℝ)) : ℝ) * (1 - (P (Ioi (0 : ℝ)) : ℝ)))
    (hvh : (P (Ioi (0 : ℝ)) : ℝ) * (1 - (P (Ioi (0 : ℝ)) : ℝ)) ≤ vhI.hi.toReal)
    (hvh_q : vhI.hi.toReal ≤ 1 / 4)
    (hsI : sI.mem (Mixture.signNoiseBudget P))
    (hs0 : s0.mem (∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P))
    (hs1 : s1.mem (∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P))
    (ho0_nn : 0 ≤ o0_r) (ho1_nn : 0 ≤ o1_r)
    (ha0_nn : 0 ≤ a0) (ha1_nn : 0 ≤ a1)
    (ha0_le : a0 ≤ a0S.toReal) (ha1_le : a1 ≤ a1S.toReal)
    (hbdd0 : ∀ᵐ x ∂Mixture.negativeSignNoise P, -o0_r ≤ x ∧ x ≤ a0)
    (hbdd1 : ∀ᵐ x ∂Mixture.positiveSignNoise P, -a1 ≤ x ∧ x ≤ o1_r)
    (hc0 : boundedCubicLoDI s0 a0S = some c0S)
    (hc1 : boundedCubicLoDI s1 a1S = some c1S)
    (hh3 : DInterval.sqrtChecked (DInterval.pow (DInterval.add ⟨vhI.hi, vhI.hi⟩ ⟨sI.hi, sI.hi⟩) 3) =
      some h3HiD)
    (hh3_pg : (⟨h3HiD.hi, h3HiD.hi⟩ : DInterval).posGuard = true) :
    let one := DInterval.ofNat 1
    let vlLo : DInterval := ⟨vlI.lo, vlI.lo⟩
    let qC0 := if SInt.blt c0S SInt.zero then DInterval.sub one ⟨plI.lo, plI.lo⟩
               else DInterval.sub one ⟨puI.hi, puI.hi⟩
    let pC1 : DInterval := if SInt.blt c1S SInt.zero then ⟨puI.hi, puI.hi⟩ else ⟨plI.lo, plI.lo⟩
    let rawRho := DInterval.add
      (DInterval.add
        (DInterval.add
          (DInterval.mul vlLo (DInterval.sub one (DInterval.mulNat 2 vlLo)))
          (DInterval.mul (DInterval.mulNat 3 vlLo) (DInterval.add ⟨s0.lo, s0.lo⟩ ⟨s1.lo, s1.lo⟩)))
        (DInterval.mul qC0 ⟨c0S, c0S⟩))
      (DInterval.mul pC1 ⟨c1S, c1S⟩)
    let rawRhoPos := SInt.maxZero rawRho.lo
    let rhoLoS := SInt.max one.lo (DInterval.divPos ⟨rawRhoPos, rawRhoPos⟩ ⟨h3HiD.hi, h3HiD.hi⟩).lo
    (signScaleH P) ^ 3 ≤ h3HiD.hi.toReal ∧
    rhoLoS.toReal ≤ thirdAbsoluteMoment P := by
  dsimp only
  set p := (P (Ioi (0 : ℝ)) : ℝ)
  set v := p * (1 - p)
  set s := Mixture.signNoiseBudget P
  set s0_r := ∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P
  set s1_r := ∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P
  set m0 := ∫ x : ℝ, x ^ 3 ∂Mixture.negativeSignNoise P
  set m1 := ∫ x : ℝ, x ^ 3 ∂Mixture.positiveSignNoise P
  have hp_ioo := hP.real_positive_weight_mem_Ioo
  have hp_coe : p = (P : Measure ℝ).real (Ioi (0 : ℝ)) := by
    simp [p, measureReal_def, ← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
  rw [← hp_coe] at hp_ioo
  have hbdd0S : ∀ᵐ x ∂Mixture.negativeSignNoise P, -o0_r ≤ x ∧ x ≤ a0S.toReal := by
    filter_upwards [hbdd0] with x hx; exact ⟨hx.1, hx.2.trans ha0_le⟩
  have hbdd1S : ∀ᵐ x ∂Mixture.positiveSignNoise P, -a1S.toReal ≤ x ∧ x ≤ o1_r := by
    filter_upwards [hbdd1] with x hx; exact ⟨by linarith [hx.1], hx.2⟩
  obtain ⟨_, _, _, _, _, ha0S_z, ha0S_lo, _, _, _⟩ :=
    bounded_centered_measure_moments _ (Mixture.signNoises_centered hP).1
      ho0_nn (ha0_nn.trans ha0_le) hbdd0S
  obtain ⟨_, ha1S_z, ha1S_lo, _, _, _, _, _, _, _⟩ :=
    bounded_centered_measure_moments _ (Mixture.signNoises_centered hP).2
      (ha1_nn.trans ha1_le) ho1_nn hbdd1S
  have hc0_le : c0S.toReal ≤ -m0 :=
    boundedCubicLoDI_sound hc0 hs0 (integral_nonneg fun x => sq_nonneg x) ha0S_z ha0S_lo
  have hc1_le : c1S.toReal ≤ m1 :=
    boundedCubicLoDI_sound hc1 hs1 (integral_nonneg fun x => sq_nonneg x) ha1S_z ha1S_lo
  set one := DInterval.ofNat 1
  set vlLo : DInterval := ⟨vlI.lo, vlI.lo⟩
  set qC0 := if SInt.blt c0S SInt.zero then DInterval.sub one ⟨plI.lo, plI.lo⟩
             else DInterval.sub one ⟨puI.hi, puI.hi⟩
  set pC1 : DInterval := if SInt.blt c1S SInt.zero then ⟨puI.hi, puI.hi⟩ else ⟨plI.lo, plI.lo⟩
  have hqC0_le : (DInterval.mul qC0 ⟨c0S, c0S⟩).lo.toReal ≤ -(1 - p) * m0 := by
    dsimp [qC0]
    split_ifs with hc0_neg
    · have hm := DInterval.mem_mul
        (DInterval.mem_sub (DInterval.mem_ofNat 1) (pt_mem plI.lo)) (pt_mem c0S)
      rw [Nat.cast_one] at hm
      have hneg : c0S.toReal < 0 := by
        have := (SInt.blt_iff_toReal_lt c0S SInt.zero).mp hc0_neg; rwa [SInt.toReal_zero] at this
      have h1 : (1 - plI.lo.toReal) * c0S.toReal ≤ (1 - p) * c0S.toReal := by
        nlinarith [hpI_box.1]
      have h2 : (1 - p) * c0S.toReal ≤ (1 - p) * (-m0) :=
        mul_le_mul_of_nonneg_left hc0_le (by linarith [hp_ioo.2])
      linarith [hm.1]
    · have hm := DInterval.mem_mul
        (DInterval.mem_sub (DInterval.mem_ofNat 1) (pt_mem puI.hi)) (pt_mem c0S)
      rw [Nat.cast_one] at hm
      have hnn : 0 ≤ c0S.toReal := by
        by_contra hlt
        have hb : SInt.blt c0S SInt.zero = true :=
          (SInt.blt_iff_toReal_lt c0S SInt.zero).mpr (by rw [SInt.toReal_zero]; exact not_le.mp hlt)
        exact hc0_neg hb
      have h1 : (1 - puI.hi.toReal) * c0S.toReal ≤ (1 - p) * c0S.toReal :=
        mul_le_mul_of_nonneg_right (by linarith [hpI_box.2]) hnn
      have h2 : (1 - p) * c0S.toReal ≤ (1 - p) * (-m0) :=
        mul_le_mul_of_nonneg_left hc0_le (by linarith [hp_ioo.2])
      linarith [hm.1]
  have hpC1_le : (DInterval.mul pC1 ⟨c1S, c1S⟩).lo.toReal ≤ p * m1 := by
    dsimp [pC1]
    split_ifs with hc1_neg
    · have hm := DInterval.mem_mul (pt_mem puI.hi) (pt_mem c1S)
      have hneg : c1S.toReal < 0 := by
        have := (SInt.blt_iff_toReal_lt c1S SInt.zero).mp hc1_neg; rwa [SInt.toReal_zero] at this
      have h1 : puI.hi.toReal * c1S.toReal ≤ p * c1S.toReal := by nlinarith [hpI_box.2]
      have h2 : p * c1S.toReal ≤ p * m1 := mul_le_mul_of_nonneg_left hc1_le hp_ioo.1.le
      linarith [hm.1]
    · have hm := DInterval.mem_mul (pt_mem plI.lo) (pt_mem c1S)
      have hnn : 0 ≤ c1S.toReal := by
        by_contra hlt
        have hb : SInt.blt c1S SInt.zero = true :=
          (SInt.blt_iff_toReal_lt c1S SInt.zero).mpr (by rw [SInt.toReal_zero]; exact not_le.mp hlt)
        exact hc1_neg hb
      have h1 : plI.lo.toReal * c1S.toReal ≤ p * c1S.toReal :=
        mul_le_mul_of_nonneg_right hpI_box.1 hnn
      have h2 : p * c1S.toReal ≤ p * m1 := mul_le_mul_of_nonneg_left hc1_le hp_ioo.1.le
      linarith [hm.1]
  have hv12 : vlI.lo.toReal * (1 - 2 * vlI.lo.toReal) ≤ v * (1 - 2 * v) :=
    (v_one_sub_two_v_mem_Icc hvl_nn (hvh.trans hvh_q) ⟨hvl, le_rfl⟩).1
  have hv3s : 3 * vlI.lo.toReal * (s0.lo.toReal + s1.lo.toReal) ≤ 3 * v * (s0_r + s1_r) := by
    have hs_sum : s0.lo.toReal + s1.lo.toReal ≤ s0_r + s1_r := add_le_add hs0.1 hs1.1
    have hs_nn0 : 0 ≤ s0_r + s1_r :=
      add_nonneg (integral_nonneg fun x => sq_nonneg x) (integral_nonneg fun x => sq_nonneg x)
    rcases le_or_gt 0 (s0.lo.toReal + s1.lo.toReal) with hsnn | hsneg
    · nlinarith [mul_le_mul hvl hs_sum hsnn (hvl_nn.trans hvl)]
    · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) hsneg.le).trans
        (mul_nonneg (by linarith) hs_nn0)
  have hbase_m := DInterval.mem_add
    (DInterval.mem_mul (pt_mem vlI.lo)
      (DInterval.mem_sub (DInterval.mem_ofNat 1) (DInterval.mem_mulNat 2 (pt_mem vlI.lo))))
    (DInterval.mem_mul (DInterval.mem_mulNat 3 (pt_mem vlI.lo))
      (DInterval.mem_add (pt_mem s0.lo) (pt_mem s1.lo)))
  rw [Nat.cast_one, Nat.cast_ofNat, Nat.cast_ofNat] at hbase_m
  set rawRho := DInterval.add
    (DInterval.add
      (DInterval.add
        (DInterval.mul vlLo (DInterval.sub one (DInterval.mulNat 2 vlLo)))
        (DInterval.mul (DInterval.mulNat 3 vlLo) (DInterval.add ⟨s0.lo, s0.lo⟩ ⟨s1.lo, s1.lo⟩)))
      (DInterval.mul qC0 ⟨c0S, c0S⟩))
    (DInterval.mul pC1 ⟨c1S, c1S⟩)
  have hraw_lo : rawRho.lo.toReal ≤ thirdAbsoluteMoment P * (signScaleH P) ^ 3 := by
    have hm1 := DInterval.mem_add
      (DInterval.mem_add hbase_m (pt_mem (DInterval.mul qC0 ⟨c0S, c0S⟩).lo))
      (pt_mem (DInterval.mul pC1 ⟨c1S, c1S⟩).lo)
    -- Note: `DInterval.add a b` has `lo = SInt.add a.lo b.lo`, which is exact!
    have hexact : rawRho.lo.toReal =
        (DInterval.add
          (DInterval.mul vlLo (DInterval.sub one (DInterval.mulNat 2 vlLo)))
          (DInterval.mul (DInterval.mulNat 3 vlLo) (DInterval.add ⟨s0.lo, s0.lo⟩ ⟨s1.lo, s1.lo⟩))).lo.toReal +
        (DInterval.mul qC0 ⟨c0S, c0S⟩).lo.toReal +
        (DInterval.mul pC1 ⟨c1S, c1S⟩).lo.toReal := by
      dsimp [rawRho]
      simp only [DInterval.add, SInt.toReal_add]
    rw [hexact, rho_mul_signScaleH_cube_eq hP]
    linarith [hbase_m.1, hv12, hv3s, hqC0_le, hpC1_le]
  have hh2_eq : (signScaleH P) ^ 2 = v + s := by
    have hw : (P (Ioi (0 : ℝ))ᶜ : ℝ) + p = 1 := by
      dsimp [p]; exact_mod_cast Mixture.partition_masses_add P (Ioi 0) measurableSet_Ioi
    rw [signScaleH_sq_eq hP]; unfold Mixture.signTotalVariance
    rw [show (P (Ioi (0 : ℝ))ᶜ : ℝ) = 1 - p by linarith]
  have hh3_m := DInterval.mem_sqrtChecked hh3
    (DInterval.mem_pow (DInterval.mem_add (pt_mem vhI.hi) (pt_mem sI.hi)) 3)
  have hh3_le : (signScaleH P) ^ 3 ≤ h3HiD.hi.toReal := by
    have hsq_eq : Real.sqrt (((signScaleH P) ^ 2) ^ 3) = (signScaleH P) ^ 3 := by
      rw [show ((signScaleH P) ^ 2) ^ 3 = ((signScaleH P) ^ 3) ^ 2 by ring,
          Real.sqrt_sq (pow_nonneg (signScaleH_pos hP).le 3)]
    rw [← hsq_eq]
    exact (Real.sqrt_le_sqrt (pow_le_pow_left₀ (sq_nonneg _)
      (by linarith [hh2_eq, hvh, hsI.2]) 3)).trans hh3_m.2
  refine ⟨hh3_le, ?_⟩
  rw [SInt.toReal_max, DInterval.toReal_ofNat_lo, Nat.cast_one]
  refine max_le hP.one_le_thirdAbsoluteMoment ?_
  have hdiv_m := DInterval.mem_divPos hh3_pg (pt_mem (SInt.maxZero rawRho.lo)) (pt_mem h3HiD.hi)
  have hh3Hi_pos : 0 < h3HiD.hi.toReal := (DInterval.posGuard_iff ⟨h3HiD.hi, h3HiD.hi⟩).mp hh3_pg
  refine hdiv_m.1.trans ?_
  rw [div_le_iff₀ hh3Hi_pos, SInt.toReal_maxZero]
  have hρ_nn : 0 ≤ thirdAbsoluteMoment P := hP.thirdAbsoluteMoment_pos.le
  exact max_le (mul_nonneg hρ_nn hh3Hi_pos.le)
    (hraw_lo.trans (mul_le_mul_of_nonneg_left hh3_le hρ_nn))

private theorem leaf_envelopes_sound {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {k : Nat} (hk : k ≤ 5) {b : Box5} {hiU : URat}
    {plI puI pI vlI vhI loI hiI lamI alI ahI alphaI ulI uhI s0 s1 a1Pt : DInterval}
    {o0S cheapS incS incLeftS incLipS gaussLipS normLoS centHiS : SInt}
    {α u : ℝ}
    (hpl_pos : b.pL.pos = true) (hpu_v : b.pU.valid = true) (hpu_le : b.pU.toReal ≤ 2 / 5)
    (hp_box : (P (Ioi (0 : ℝ)) : ℝ) ∈ Icc b.pL.toReal b.pU.toReal)
    (hplI : plI.mem b.pL.toReal) (hpuI : puI.mem b.pU.toReal)
    (hpI_all : ∀ x ∈ Icc b.pL.toReal b.pU.toReal, pI.mem x)
    (hvlI : vlI.mem (b.pL.toReal * (1 - b.pL.toReal)))
    (hvhI : vhI.mem (b.pU.toReal * (1 - b.pU.toReal)))
    (_hlamLv : b.lamL.valid = true) (_hhiUv : hiU.valid = true)
    (hlam_box : 5 * Mixture.signNoiseBudget P ∈ Icc b.lamL.toReal hiU.toReal)
    (hloI : loI.mem b.lamL.toReal) (hhiI : hiI.mem hiU.toReal)
    (hlamI : lamI.mem (5 * Mixture.signNoiseBudget P))
    (halI : alI.mem b.alL.toReal) (hahI : ahI.mem b.alU.toReal)
    (hal0 : 0 ≤ b.alL.toReal) (hah1 : b.alU.toReal ≤ 1)
    (hα_box : α ∈ Icc b.alL.toReal b.alU.toReal) (halphaI : alphaI.mem α)
    (hulI : ulI.mem b.uL.toReal) (huhI : uhI.mem b.uU.toReal)
    (hu_box : u ∈ Icc b.uL.toReal b.uU.toReal)
    (hs0 : s0.mem (∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P))
    (hs1 : s1.mem (∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P))
    (hOut0 : ∀ᵐ x ∂Mixture.negativeSignNoise P, -o0S.toReal ≤ x)
    (hIn1 : ∀ᵐ x ∂Mixture.positiveSignNoise P, -a1Pt.lo.toReal ≤ x)
    (ha1Pt_m : a1Pt.mem a1Pt.lo.toReal)
    (hα0 : (1 - (P (Ioi (0 : ℝ)) : ℝ)) * (∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P) =
      (1 - α) * Mixture.signNoiseBudget P)
    (hα1 : (P (Ioi (0 : ℝ)) : ℝ) * (∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P) =
      α * Mixture.signNoiseBudget P)
    (hnV_pg : (⟨(DInterval.mulNat 5 ⟨vlI.lo, vlI.lo⟩).lo,
                (DInterval.mulNat 5 ⟨vhI.hi, vhI.hi⟩).hi⟩ : DInterval).posGuard = true)
    (hcheap : (let nVl := DInterval.mulNat 5 ⟨vlI.lo, vlI.lo⟩
               let nVh := DInterval.mulNat 5 ⟨vhI.hi, vhI.hi⟩
               let nV : DInterval := ⟨nVl.lo, nVh.hi⟩
               let vRaw := DInterval.mul lamI
                 (DInterval.add (DInterval.ofNat 1)
                   (DInterval.divPos
                     (DInterval.mul
                       (DInterval.sub (DInterval.ofNat k) (DInterval.mulNat 5 pI))
                       (DInterval.sub alphaI pI)) nV))
               let vSum := DInterval.add (DInterval.mulNat (Nat.sub 5 k) s0) (DInterval.mulNat k s1)
               let vInt : DInterval := ⟨SInt.max (SInt.maxZero vRaw.lo) vSum.lo, SInt.min vRaw.hi vSum.hi⟩
               if SInt.blt uhI.hi SInt.zero then
                 let vMaxPt : DInterval := ⟨vInt.hi, vInt.hi⟩
                 let denCh := DInterval.add vMaxPt (DInterval.sq ⟨uhI.hi, uhI.hi⟩)
                 if denCh.posGuard then some (DInterval.divPos vMaxPt denCh).hi else none
               else some (DInterval.ofNat 1).lo) = some cheapS)
    (_hvInt_nn_b : (let nVl := DInterval.mulNat 5 ⟨vlI.lo, vlI.lo⟩
                   let nVh := DInterval.mulNat 5 ⟨vhI.hi, vhI.hi⟩
                   let nV : DInterval := ⟨nVl.lo, nVh.hi⟩
                   let vRaw := DInterval.mul lamI
                     (DInterval.add (DInterval.ofNat 1)
                       (DInterval.divPos
                         (DInterval.mul
                           (DInterval.sub (DInterval.ofNat k) (DInterval.mulNat 5 pI))
                           (DInterval.sub alphaI pI)) nV))
                   let vSum := DInterval.add (DInterval.mulNat (Nat.sub 5 k) s0) (DInterval.mulNat k s1)
                   SInt.ble SInt.zero (SInt.max (SInt.maxZero vRaw.lo) vSum.lo)) = true)
    (hinc : incomingPerCount5DI k b.pL b.pU plI puI pI loI hiI lamI alI ahI alphaI ulI uhI
              s0 s1 ⟨o0S, o0S⟩ a1Pt
              (DInterval.mulNat 5 ⟨vlI.lo, vlI.lo⟩) (DInterval.mulNat 5 ⟨vhI.hi, vhI.hi⟩) =
            some (incS, incLeftS, incLipS, gaussLipS))
    (hnorm : (let nVl := DInterval.mulNat 5 ⟨vlI.lo, vlI.lo⟩
              let nVh := DInterval.mulNat 5 ⟨vhI.hi, vhI.hi⟩
              let numNorm := DInterval.sub (DInterval.add (DInterval.ofNat k) ulI) (DInterval.mulNat 5 puI)
              let denNorm : DInterval :=
                if SInt.ble SInt.zero numNorm.lo then DInterval.add nVh hiI
                else if SInt.ble numNorm.hi SInt.zero then DInterval.add nVl loI
                else ⟨(DInterval.add nVl loI).lo, (DInterval.add nVh hiI).hi⟩
              normalLowerDI numNorm denNorm) = some normLoS)
    (hcent : centeredBinomGauss5DI k b.pL b.pU plI puI pI loI hiI ulI
               (DInterval.mulNat 5 ⟨vlI.lo, vlI.lo⟩) (DInterval.mulNat 5 ⟨vhI.hi, vhI.hi⟩) =
             some centHiS) :
    let p := (P (Ioi (0 : ℝ)) : ℝ)
    let sr := Real.sqrt 5 * signScaleH P
    let μ_pair := Mixture.pairedNoiseLaw (Mixture.negativeSignNoise P) (Mixture.positiveSignNoise P) 5
    let nVl := DInterval.mulNat 5 ⟨vlI.lo, vlI.lo⟩
    let nVh := DInterval.mulNat 5 ⟨vhI.hi, vhI.hi⟩
    let nV : DInterval := ⟨nVl.lo, nVh.hi⟩
    let vRaw := DInterval.mul lamI
      (DInterval.add (DInterval.ofNat 1)
        (DInterval.divPos
          (DInterval.mul
            (DInterval.sub (DInterval.ofNat k) (DInterval.mulNat 5 pI))
            (DInterval.sub alphaI pI)) nV))
    let vSum := DInterval.add (DInterval.mulNat (Nat.sub 5 k) s0) (DInterval.mulNat k s1)
    let vInt : DInterval := ⟨SInt.max (SInt.maxZero vRaw.lo) vSum.lo, SInt.min vRaw.hi vSum.hi⟩
    vInt.mem (Mixture.signCountVariance P 5 k) ∧
    1 - cheapS.toReal ≤ μ_pair.real {ω | u < commonNoiseSum 5 k (fun i => (ω i).1) (fun i => (ω i).2)} ∧
    (∑ j ∈ Finset.range (k + 1), signBinomWeight 5 p j) ≤
      (binom5CumHiAux plI (Nat.add k 1)).toReal ∧
    normLoS.toReal ≤ gaussianCDF (((k : ℝ) + b.uL.toReal - 5 * p) / sr) ∧
    (∑ j ∈ Finset.range (k + 1), signBinomWeight 5 p j) -
        gaussianCDF (((k : ℝ) + b.uL.toReal - 5 * p) / sr) ≤ centHiS.toReal ∧
    (∑ j ∈ Finset.Ico (k + 1) 6,
      signBinomWeight 5 p j *
        μ_pair.real {ω | commonNoiseSum 5 j (fun i => (ω i).1) (fun i => (ω i).2) ≤
          u - ((j : ℝ) - (k : ℝ))}) -
        gaussianCDF (((k : ℝ) + u - 5 * p) / sr) ≤
      incS.toReal - gaussianCDF (((k : ℝ) + b.uL.toReal - 5 * p) / sr) ∧
    (∑ j ∈ Finset.Ico (k + 1) 6,
      signBinomWeight 5 p j *
        μ_pair.real {ω | commonNoiseSum 5 j (fun i => (ω i).1) (fun i => (ω i).2) ≤
          u - ((j : ℝ) - (k : ℝ))}) -
        gaussianCDF (((k : ℝ) + u - 5 * p) / sr) ≤
      incLeftS.toReal - gaussianCDF (((k : ℝ) + b.uL.toReal - 5 * p) / sr) +
        (incLipS.toReal - gaussLipS.toReal) * (u - b.uL.toReal) := by
  dsimp only at hcheap hnorm ⊢
  set p := (P (Ioi (0 : ℝ)) : ℝ)
  set s := Mixture.signNoiseBudget P
  set lam := 5 * s
  set sr := Real.sqrt 5 * signScaleH P
  set s0_r := ∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P
  set s1_r := ∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P
  set μ_pair := Mixture.pairedNoiseLaw (Mixture.negativeSignNoise P) (Mixture.positiveSignNoise P) 5
  have hpl_v : b.pL.valid = true := URat.valid_of_pos hpl_pos
  have hp_pos : 0 < p := (URat.toReal_pos_of_pos hpl_pos).trans_le hp_box.1
  have hq_pos : 0 < 1 - p := by linarith [hp_box.2, hpu_le]
  set nVl := DInterval.mulNat 5 ⟨vlI.lo, vlI.lo⟩
  set nVh := DInterval.mulNat 5 ⟨vhI.hi, vhI.hi⟩
  set nV : DInterval := ⟨nVl.lo, nVh.hi⟩
  have hnVl_all : ∀ x ∈ Icc b.pL.toReal b.pU.toReal, 5 * vlI.lo.toReal ≤ 5 * (x * (1 - x)) := by
    intro x hx
    have := pq_mono_below_half hx.1 (hx.2.trans (by linarith [hpu_le]))
    linarith [hvlI.1]
  have hnVh_all : ∀ x ∈ Icc b.pL.toReal b.pU.toReal, 5 * (x * (1 - x)) ≤ 5 * vhI.hi.toReal := by
    intro x hx
    have := pq_mono_below_half hx.2 (by linarith [hpu_le])
    linarith [hvhI.2]
  have hnVl_m : nVl.mem (5 * vlI.lo.toReal) := by
    simpa [nVl] using DInterval.mem_mulNat 5 (pt_mem vlI.lo)
  have hnVh_m : nVh.mem (5 * vhI.hi.toReal) := by
    simpa [nVh] using DInterval.mem_mulNat 5 (pt_mem vhI.hi)
  have hnV_m : nV.mem (5 * (p * (1 - p))) :=
    ⟨hnVl_m.1.trans (hnVl_all p hp_box), (hnVh_all p hp_box).trans hnVh_m.2⟩
  -- `vInt.mem (Mixture.signCountVariance P 5 k)`:
  have hVk_id : Mixture.signCountVariance P 5 k =
      lam * (1 + ((k : ℝ) - 5 * p) * (α - p) / (5 * (p * (1 - p)))) := by
    rw [Mixture.signCountVariance_eq_budget P 5 k hk]
    have hs_diff : s1_r - s0_r = s * (α - p) / (p * (1 - p)) := by
      have hs0_d : s0_r = (1 - α) * s / (1 - p) := by field_simp [hq_pos.ne']; linarith [hα0]
      have hs1_d : s1_r = α * s / p := by field_simp [hp_pos.ne']; linarith [hα1]
      rw [hs0_d, hs1_d]; field_simp [hp_pos.ne', hq_pos.ne']; ring
    rw [hs_diff]; dsimp [lam]; field_simp [hp_pos.ne', hq_pos.ne']; ring
  set vRaw := DInterval.mul lamI
    (DInterval.add (DInterval.ofNat 1)
      (DInterval.divPos
        (DInterval.mul
          (DInterval.sub (DInterval.ofNat k) (DInterval.mulNat 5 pI))
          (DInterval.sub alphaI pI)) nV))
  set vSum := DInterval.add (DInterval.mulNat (Nat.sub 5 k) s0) (DInterval.mulNat k s1)
  have hvRaw_m : vRaw.mem (Mixture.signCountVariance P 5 k) := by
    rw [hVk_id]
    exact DInterval.mem_mul hlamI
      (DInterval.mem_add (by simpa using DInterval.mem_ofNat 1)
        (DInterval.mem_divPos hnV_pg
          (DInterval.mem_mul
            (DInterval.mem_sub (DInterval.mem_ofNat k) (DInterval.mem_mulNat 5 (hpI_all p hp_box)))
            (DInterval.mem_sub halphaI (hpI_all p hp_box))) hnV_m))
  have hvSum_m : vSum.mem (Mixture.signCountVariance P 5 k) := by
    unfold Mixture.signCountVariance
    exact DInterval.mem_add (DInterval.mem_mulNat (5 - k) hs0) (DInterval.mem_mulNat k hs1)
  have hVk_nn : 0 ≤ Mixture.signCountVariance P 5 k := by
    unfold Mixture.signCountVariance
    exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (integral_nonneg fun x => sq_nonneg x))
      (mul_nonneg (Nat.cast_nonneg _) (integral_nonneg fun x => sq_nonneg x))
  set vInt : DInterval := ⟨SInt.max (SInt.maxZero vRaw.lo) vSum.lo, SInt.min vRaw.hi vSum.hi⟩
  have hvInt_m : vInt.mem (Mixture.signCountVariance P 5 k) := by
    constructor
    · dsimp [vInt]; rw [SInt.toReal_max, SInt.toReal_maxZero]
      exact max_le (max_le hVk_nn hvRaw_m.1) hvSum_m.1
    · dsimp [vInt]; rw [SInt.toReal_min]; exact le_min hvRaw_m.2 hvSum_m.2
  -- `cheapOpt`:
  have hcheap_bound : 1 - cheapS.toReal ≤
      μ_pair.real {ω | u < commonNoiseSum 5 k (fun i => (ω i).1) (fun i => (ω i).2)} := by
    have hWm : Measurable (fun ω : Fin 5 → ℝ × ℝ =>
        commonNoiseSum 5 k (fun i => (ω i).1) (fun i => (ω i).2)) :=
      measurable_commonNoiseSum
        (fun i => measurable_fst.comp (measurable_pi_apply i))
        (fun i => measurable_snd.comp (measurable_pi_apply i)) k
    have hcompl := closedProbability_eq_one_sub_strict (μ := μ_pair) hWm u
    change (if SInt.blt uhI.hi SInt.zero then
      let vMaxPt : DInterval := ⟨vInt.hi, vInt.hi⟩
      let denCh := DInterval.add vMaxPt (DInterval.sq ⟨uhI.hi, uhI.hi⟩)
      if denCh.posGuard then some (DInterval.divPos vMaxPt denCh).hi else none
      else some (DInterval.ofNat 1).lo) = some cheapS at hcheap
    by_cases huh_neg : SInt.blt uhI.hi SInt.zero = true
    · simp only [huh_neg, ↓reduceIte] at hcheap
      by_cases hden_pg : (DInterval.add ⟨vInt.hi, vInt.hi⟩ (DInterval.sq ⟨uhI.hi, uhI.hi⟩)).posGuard = true
      · simp only [hden_pg, ↓reduceIte] at hcheap
        injection hcheap with h'; subst h'
        have huh_lt0 : uhI.hi.toReal < 0 := by
          have := (SInt.blt_iff_toReal_lt uhI.hi SInt.zero).mp huh_neg; rwa [SInt.toReal_zero] at this
        have hu_lt0 : u < 0 := (hu_box.2.trans huhI.2).trans_lt huh_lt0
        have hcant := prob_commonNoiseSum_le_cantelli
          (Mixture.negativeSignNoise P) (Mixture.positiveSignNoise P)
          (Mixture.signNoises_integrable_sq hP).1 (Mixture.signNoises_integrable_sq hP).2
          (Mixture.signNoises_centered hP).1 (Mixture.signNoises_centered hP).2
          hk (hVk_nn.trans hvInt_m.2) hvInt_m.2 (neg_pos.mpr hu_lt0)
        rw [neg_neg] at hcant
        have huh_sq_pos : 0 < uhI.hi.toReal ^ 2 := by
          rw [← neg_sq]; exact sq_pos_of_pos (neg_pos.mpr huh_lt0)
        have huh_sq_le : uhI.hi.toReal ^ 2 ≤ (-u) ^ 2 := by nlinarith [hu_box.2, huhI.2, huh_lt0]
        have hdiv_le : vInt.hi.toReal / (vInt.hi.toReal + (-u) ^ 2) ≤
            vInt.hi.toReal / (vInt.hi.toReal + uhI.hi.toReal ^ 2) :=
          div_le_div_of_nonneg_left (hVk_nn.trans hvInt_m.2)
            (by linarith [hVk_nn, hvInt_m.2, huh_sq_pos]) (by linarith)
        have hm := DInterval.mem_divPos hden_pg (pt_mem vInt.hi)
          (DInterval.mem_add (pt_mem vInt.hi) (DInterval.mem_sq (pt_mem uhI.hi)))
        linarith [hcompl, hcant, hdiv_le, hm.2]
      · simp only [hden_pg, Bool.false_eq_true, ↓reduceIte] at hcheap
        cases hcheap
    · simp only [huh_neg, Bool.false_eq_true, ↓reduceIte] at hcheap
      injection hcheap with h'; subst h'
      rw [DInterval.toReal_ofNat_lo, Nat.cast_one, sub_self]
      exact measureReal_nonneg
  -- `cumBkHi`, `normLoS`, `centHiS`, `incomingPerCount5DI`:
  have hcum := binom5CumHiAux_sound hplI b.pL.toReal_nonneg (by linarith [hp_box.2, hpu_le])
    hp_box.1 (k + 1)
  have hsr_sq : sr ^ 2 = 5 * (p * (1 - p)) + lam := by
    dsimp [sr, lam]
    have hw : (P (Ioi (0 : ℝ))ᶜ : ℝ) + p = 1 := by
      dsimp [p]; exact_mod_cast Mixture.partition_masses_add P (Ioi 0) measurableSet_Ioi
    rw [mul_pow, Real.sq_sqrt (by norm_num), signScaleH_sq_eq hP]
    unfold Mixture.signTotalVariance
    rw [show (P (Ioi (0 : ℝ))ᶜ : ℝ) = 1 - p by linarith]; ring
  have hsr_pos : 0 < sr := mul_pos (Real.sqrt_pos.mpr (by norm_num)) (signScaleH_pos hP)
  have hsr_eq_sqrt : Real.sqrt (5 * (p * (1 - p)) + lam) = sr := by
    rw [← hsr_sq, Real.sqrt_sq hsr_pos.le]
  -- `normLoS`:
  set numNorm := DInterval.sub (DInterval.add (DInterval.ofNat k) ulI) (DInterval.mulNat 5 puI)
  have hnum_m : numNorm.mem ((k : ℝ) + b.uL.toReal - 5 * b.pU.toReal) := by
    simpa [numNorm] using DInterval.mem_sub
      (DInterval.mem_add (DInterval.mem_ofNat k) hulI) (DInterval.mem_mulNat 5 hpuI)
  have hnum_le_p : (k : ℝ) + b.uL.toReal - 5 * b.pU.toReal ≤ (k : ℝ) + b.uL.toReal - 5 * p := by
    linarith [hp_box.2]
  have hnorm_bound : normLoS.toReal ≤ gaussianCDF (((k : ℝ) + b.uL.toReal - 5 * p) / sr) := by
    split_ifs at hnorm with hn_pos hn_neg
    · have hden_m := DInterval.mem_add hnVh_m hhiI
      have hnl := normalLowerDI_sound hnorm hnum_m hden_m
      have hn0 : 0 ≤ (k : ℝ) + b.uL.toReal - 5 * b.pU.toReal := by
        have hb := (SInt.ble_iff_toReal_le SInt.zero numNorm.lo).mp hn_pos
        rw [SInt.toReal_zero] at hb; exact hb.trans hnum_m.1
      have hden_ge : sr ≤ Real.sqrt (5 * vhI.hi.toReal + hiU.toReal) := by
        rw [← hsr_eq_sqrt]
        exact Real.sqrt_le_sqrt (by linarith [hnVh_all p hp_box, hlam_box.2])
      have harg : ((k : ℝ) + b.uL.toReal - 5 * b.pU.toReal) /
            Real.sqrt (5 * vhI.hi.toReal + hiU.toReal) ≤
          ((k : ℝ) + b.uL.toReal - 5 * p) / sr :=
        (div_le_div_of_nonneg_left hn0 hsr_pos hden_ge).trans
          (div_le_div_of_nonneg_right hnum_le_p hsr_pos.le)
      exact hnl.trans (gaussianCDF_mono harg)
    · have hden_m := DInterval.mem_add hnVl_m hloI
      have hnl := normalLowerDI_sound hnorm hnum_m hden_m
      have hn0 : (k : ℝ) + b.uL.toReal - 5 * b.pU.toReal ≤ 0 := by
        have hb := (SInt.ble_iff_toReal_le numNorm.hi SInt.zero).mp hn_neg
        rw [SInt.toReal_zero] at hb; exact hnum_m.2.trans hb
      have hden_pos : 0 < Real.sqrt (5 * vlI.lo.toReal + b.lamL.toReal) := by
        have hnV_pos : 0 < nVl.lo.toReal := (DInterval.posGuard_iff nV).mp hnV_pg
        exact Real.sqrt_pos.mpr (by linarith [hnVl_m.1, b.lamL.toReal_nonneg])
      have hden_le : Real.sqrt (5 * vlI.lo.toReal + b.lamL.toReal) ≤ sr := by
        rw [← hsr_eq_sqrt]
        exact Real.sqrt_le_sqrt (by linarith [hnVl_all p hp_box, hlam_box.1])
      have harg1 : ((k : ℝ) + b.uL.toReal - 5 * b.pU.toReal) /
            Real.sqrt (5 * vlI.lo.toReal + b.lamL.toReal) ≤
          ((k : ℝ) + b.uL.toReal - 5 * b.pU.toReal) / sr := by
        rw [div_le_div_iff₀ hden_pos hsr_pos]
        nlinarith
      exact hnl.trans (gaussianCDF_mono (harg1.trans
        (div_le_div_of_nonneg_right hnum_le_p hsr_pos.le)))
    · have hden_m : (⟨(DInterval.add nVl loI).lo, (DInterval.add nVh hiI).hi⟩ : DInterval).mem (sr ^ 2) := by
        rw [hsr_sq]
        exact ⟨le_trans (DInterval.mem_add hnVl_m hloI).1 (by linarith [hnVl_all p hp_box, hlam_box.1]),
               le_trans (by linarith [hnVh_all p hp_box, hlam_box.2]) (DInterval.mem_add hnVh_m hhiI).2⟩
      have hnl := normalLowerDI_sound hnorm hnum_m hden_m
      rw [Real.sqrt_sq hsr_pos.le] at hnl
      exact hnl.trans (gaussianCDF_mono (div_le_div_of_nonneg_right hnum_le_p hsr_pos.le))
  -- `centHiS` (at `u := b.uL.toReal`, `le_rfl`):
  have hcent_bound := centeredBinomGauss5DI_sound hk hcent hpl_pos hpu_v (by linarith [hpu_le]) hp_box
    hplI hpuI hpI_all b.lamL.toReal_nonneg hloI hhiI hlam_box hulI le_rfl
    hnVl_m hnVl_all hnVh_m hnVh_all
  rw [hsr_eq_sqrt] at hcent_bound
  -- `incomingPerCount5DI`:
  obtain ⟨hinc_tot, hinc_aff⟩ := incomingPerCount5DI_sound hP hk hinc hpl_v hpu_v (by linarith [hpu_le]) hp_box
    hplI hpuI (hpI_all p hp_box) (hloI.1.trans hlam_box.1) hhiI hlam_box.2 hlamI
    halI hahI hal0 hah1 hα_box halphaI hulI huhI hu_box hs0 hs1
    (pt_mem o0S) ha1Pt_m hOut0 hIn1 hα0 hα1
    hnVl_m (hnVl_all p hp_box) hnVh_m (hnVh_all p hp_box)
  exact ⟨hvInt_m, hcheap_bound, hcum, hnorm_bound, hcent_bound, hinc_tot, hinc_aff⟩

private theorem leaf_planes_sound {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hρ_hi : thirdAbsoluteMoment P ≤ 11 / 10)
    {b : Box5} {plI puI vlI vhI sI s0 s1 h3HiD h3LoD : DInterval}
    {o0S o1S a0lS a0S a1S dS dCapS rhoLoS xlS xhS ylS yhS c0uS c1uS : SInt}
    {a0 a1 : ℝ}
    (hp_box : (P (Ioi (0 : ℝ)) : ℝ) ∈ Icc b.pL.toReal b.pU.toReal)
    (hpU_25 : b.pU.toReal ≤ 2 / 5)
    (hplI : plI.mem b.pL.toReal) (hpuI : puI.mem b.pU.toReal)
    (hvl_nn : 0 ≤ vlI.lo.toReal)
    (hvl : vlI.lo.toReal ≤ (P (Ioi (0 : ℝ)) : ℝ) * (1 - (P (Ioi (0 : ℝ)) : ℝ)))
    (hvh : (P (Ioi (0 : ℝ)) : ℝ) * (1 - (P (Ioi (0 : ℝ)) : ℝ)) ≤ vhI.hi.toReal)
    (hvh_q : vhI.hi.toReal ≤ 1 / 4)
    (hs_nn : 0 ≤ sI.lo.toReal)
    (hsI : sI.mem (Mixture.signNoiseBudget P))
    (hs0_nn : 0 ≤ s0.lo.toReal) (hs0 : s0.mem (∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P))
    (hs1_nn : 0 ≤ s1.lo.toReal) (hs1 : s1.mem (∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P))
    (ho0_pos : 0 < o0S.toReal) (ho1_pos : 0 < o1S.toReal)
    (ha0_nn : 0 ≤ a0) (ha1_nn : 0 ≤ a1)
    (ha0_in : a0 ∈ Icc a0lS.toReal a0S.toReal)
    (ha1_le : a1 ≤ a1S.toReal)
    (ha_sum : a0 + a1 ≤ dS.toReal)
    (hbdd0 : ∀ᵐ x ∂Mixture.negativeSignNoise P, -o0S.toReal ≤ x ∧ x ≤ a0)
    (hbdd1 : ∀ᵐ x ∂Mixture.positiveSignNoise P, -a1 ≤ x ∧ x ≤ o1S.toReal)
    (hdDef_le : supportGapDefect P ≤ dCapS.toReal)
    (hh3_hi : (signScaleH P) ^ 3 ≤ h3HiD.hi.toReal)
    (hrho_lo : rhoLoS.toReal ≤ thirdAbsoluteMoment P)
    (_hrho_pos : 0 < rhoLoS.toReal)
    (hhp : ∀ {σ : ℝ}, σ ≤ Real.sqrt 10 →
      bernoulliDefectSq σ (P (Ioi (0 : ℝ)) : ℝ) +
        6 * ((P (Ioi (0 : ℝ)) : ℝ) * (1 - (P (Ioi (0 : ℝ)) : ℝ))) * inwardConcaveF a0 a1 +
        (1 - (P (Ioi (0 : ℝ)) : ℝ)) * (∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P) *
          (3 * (P (Ioi (0 : ℝ)) : ℝ) * (σ + 3) - 6 * a0) +
        (P (Ioi (0 : ℝ)) : ℝ) * (∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P) *
          (3 * (1 - (P (Ioi (0 : ℝ)) : ℝ)) * (σ + 1) - 6 * a1) -
        (σ + 1) * (1 - (P (Ioi (0 : ℝ)) : ℝ)) * (∫ x : ℝ, x ^ 3 ∂Mixture.negativeSignNoise P) +
        (σ - 1) * (P (Ioi (0 : ℝ)) : ℝ) * (∫ x : ℝ, x ^ 3 ∂Mixture.positiveSignNoise P) ≤
      supportGapDefect P * (signScaleH P) ^ 3)
    (hxl : boundedCubicLoDI s0 o0S = some xlS)
    (hxh : cubicUpperHiDI s0 a0S = some xhS)
    (hyl : boundedCubicLoDI s1 a1S = some ylS)
    (hyh : cubicUpperHiDI s1 o1S = some yhS)
    (hc0u : cubicUpperHiDI s0 o0S = some c0uS)
    (hc1u : cubicUpperHiDI s1 o1S = some c1uS)
    (hh3L : DInterval.sqrtChecked (DInterval.pow (DInterval.add ⟨vlI.lo, vlI.lo⟩ ⟨sI.lo, sI.lo⟩) 3) =
      some h3LoD)
    (hh3L_pg : (⟨h3LoD.lo, h3LoD.lo⟩ : DInterval).posGuard = true)
    {planesOut : List (DInterval × DInterval × DInterval)} {offsetLoSOut : SInt}
    (hbuild : buildLeafPlanesDI plI puI ⟨vlI.lo, vlI.lo⟩ ⟨vhI.hi, vhI.hi⟩ s0 s1
      ⟨o0S, o0S⟩ ⟨o1S, o1S⟩ ⟨h3HiD.hi, h3HiD.hi⟩ ⟨rhoLoS, rhoLoS⟩ ⟨h3LoD.lo, h3LoD.lo⟩
      a0lS a0S a1S dS dCapS xlS xhS ylS yhS c0uS c1uS = (planesOut, offsetLoSOut)) :
    let one := DInterval.ofNat 1
    let pmI := DInterval.divNat (DInterval.add plI puI) 2
    let cxRho := DInterval.neg (DInterval.sub one pmI)
    let cyRho := pmI
    let m0 := ∫ x : ℝ, x ^ 3 ∂Mixture.negativeSignNoise P
    let m1 := ∫ x : ℝ, x ^ 3 ∂Mixture.positiveSignNoise P
    let pm := (b.pL.toReal + b.pU.toReal) / 2
    (⟨xlS, xhS⟩ : DInterval).mem m0 ∧
    (⟨ylS, yhS⟩ : DInterval).mem m1 ∧
    cxRho.mem (-(1 - pm)) ∧
    cyRho.mem pm ∧
    offsetLoSOut.toReal + (-(1 - pm) * m0 + pm * m1) ≤ thirdAbsoluteMoment P * (signScaleH P) ^ 3 ∧
    PlaneListValid m0 m1 planesOut := by
  unfold buildLeafPlanesDI at hbuild
  dsimp (config := { iota := false, proj := false }) only at hbuild ⊢
  injection hbuild with hpl_eq hoff_eq
  subst hpl_eq hoff_eq
  set p := (P (Ioi (0 : ℝ)) : ℝ)
  set v := p * (1 - p)
  set s := Mixture.signNoiseBudget P
  set h := signScaleH P
  set s0_r := ∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P
  set s1_r := ∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P
  set m0 := ∫ x : ℝ, x ^ 3 ∂Mixture.negativeSignNoise P
  set m1 := ∫ x : ℝ, x ^ 3 ∂Mixture.positiveSignNoise P
  have hp_ioo := hP.real_positive_weight_mem_Ioo
  have hp_coe : p = (P : Measure ℝ).real (Ioi (0 : ℝ)) := by
    simp [p, measureReal_def, ← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
  rw [← hp_coe] at hp_ioo
  have hpI_box : p ∈ Icc plI.lo.toReal puI.hi.toReal :=
    ⟨hplI.1.trans hp_box.1, hp_box.2.trans hpuI.2⟩
  have hbdd0S : ∀ᵐ x ∂Mixture.negativeSignNoise P, -o0S.toReal ≤ x ∧ x ≤ a0S.toReal := by
    filter_upwards [hbdd0] with x hx; exact ⟨hx.1, hx.2.trans ha0_in.2⟩
  have hbdd1S : ∀ᵐ x ∂Mixture.positiveSignNoise P, -a1S.toReal ≤ x ∧ x ≤ o1S.toReal := by
    filter_upwards [hbdd1] with x hx; exact ⟨by linarith [hx.1], hx.2⟩
  obtain ⟨hs0_LR, ho0_z, ho0_lo, ha0S_z, ha0S_hi, _, _, ho0_nz, ho0_nhi, _⟩ :=
    bounded_centered_measure_moments _ (Mixture.signNoises_centered hP).1
      ho0_pos.le (ha0_nn.trans ha0_in.2) hbdd0S
  obtain ⟨hs1_LR, ha1S_z, ha1S_lo, ho1_z, ho1_hi, _, _, _, _, _⟩ :=
    bounded_centered_measure_moments _ (Mixture.signNoises_centered hP).2
      (ha1_nn.trans ha1_le) ho1_pos.le hbdd1S
  have hm0_m : (⟨xlS, xhS⟩ : DInterval).mem m0 :=
    ⟨boundedCubicLoDI_sound hxl hs0 (hs0_nn.trans hs0.1) ho0_z ho0_lo,
     cubicUpperHiDI_sound hxh hs0 (hs0_nn.trans hs0.1) ha0S_z ha0S_hi⟩
  have hm1_m : (⟨ylS, yhS⟩ : DInterval).mem m1 :=
    ⟨boundedCubicLoDI_sound hyl hs1 (hs1_nn.trans hs1.1) ha1S_z ha1S_lo,
     cubicUpperHiDI_sound hyh hs1 (hs1_nn.trans hs1.1) ho1_z ho1_hi⟩
  have hc0u_ge : -m0 ≤ c0uS.toReal :=
    cubicUpperHiDI_sound hc0u hs0 (hs0_nn.trans hs0.1) ho0_nz ho0_nhi
  have hc1u_ge : m1 ≤ c1uS.toReal :=
    cubicUpperHiDI_sound hc1u hs1 (hs1_nn.trans hs1.1) ho1_z ho1_hi
  -- `h3Lo ≤ h^3` and `ρ ≤ rhohS`:
  have hh2_eq : h ^ 2 = v + s := by
    have hw : (P (Ioi (0 : ℝ))ᶜ : ℝ) + p = 1 := by
      dsimp [p]; exact_mod_cast Mixture.partition_masses_add P (Ioi 0) measurableSet_Ioi
    rw [signScaleH_sq_eq hP]; unfold Mixture.signTotalVariance
    rw [show (P (Ioi (0 : ℝ))ᶜ : ℝ) = 1 - p by linarith]
  have hh3L_m := DInterval.mem_sqrtChecked hh3L
    (DInterval.mem_pow (DInterval.mem_add (pt_mem vlI.lo) (pt_mem sI.lo)) 3)
  have hh3L_pos : 0 < h3LoD.lo.toReal := (DInterval.posGuard_iff ⟨h3LoD.lo, h3LoD.lo⟩).mp hh3L_pg
  have hh3L_le : h3LoD.lo.toReal ≤ h ^ 3 := by
    have hsq_eq : Real.sqrt ((h ^ 2) ^ 3) = h ^ 3 := by
      rw [show (h ^ 2) ^ 3 = (h ^ 3) ^ 2 by ring, Real.sqrt_sq (pow_nonneg (signScaleH_pos hP).le 3)]
    rw [← hsq_eq]
    have hlo_nn : 0 ≤ vlI.lo.toReal + sI.lo.toReal := add_nonneg hvl_nn hs_nn
    exact hh3L_m.1.trans (Real.sqrt_le_sqrt (pow_le_pow_left₀ hlo_nn (by linarith [hh2_eq, hvl, hsI.1]) 3))
  set one := DInterval.ofNat 1
  set vlLo : DInterval := ⟨vlI.lo, vlI.lo⟩
  set vhHi : DInterval := ⟨vhI.hi, vhI.hi⟩
  set qC0u := if SInt.blt c0uS SInt.zero then DInterval.sub one ⟨puI.hi, puI.hi⟩
              else DInterval.sub one ⟨plI.lo, plI.lo⟩
  set pC1u : DInterval := if SInt.blt c1uS SInt.zero then ⟨plI.lo, plI.lo⟩ else ⟨puI.hi, puI.hi⟩
  have hqC0u_ge : -(1 - p) * m0 ≤ (DInterval.mul qC0u ⟨c0uS, c0uS⟩).hi.toReal := by
    dsimp [qC0u]
    split_ifs with hc_neg
    · have hm := DInterval.mem_mul
        (DInterval.mem_sub (DInterval.mem_ofNat 1) (pt_mem puI.hi)) (pt_mem c0uS)
      rw [Nat.cast_one] at hm
      have hneg : c0uS.toReal < 0 := by
        have := (SInt.blt_iff_toReal_lt c0uS SInt.zero).mp hc_neg; rwa [SInt.toReal_zero] at this
      have h1 : (1 - p) * (-m0) ≤ (1 - p) * c0uS.toReal :=
        mul_le_mul_of_nonneg_left hc0u_ge (by linarith only [hp_ioo.2])
      have h2 : (1 - p) * c0uS.toReal ≤ (1 - puI.hi.toReal) * c0uS.toReal := by
        nlinarith only [hpI_box.2, hneg]
      linarith only [h1, h2, hm.2]
    · have hm := DInterval.mem_mul
        (DInterval.mem_sub (DInterval.mem_ofNat 1) (pt_mem plI.lo)) (pt_mem c0uS)
      rw [Nat.cast_one] at hm
      have hnn : 0 ≤ c0uS.toReal := by
        by_contra hlt
        exact hc_neg ((SInt.blt_iff_toReal_lt c0uS SInt.zero).mpr (by rw [SInt.toReal_zero]; linarith only [hlt]))
      have h1 : (1 - p) * (-m0) ≤ (1 - p) * c0uS.toReal :=
        mul_le_mul_of_nonneg_left hc0u_ge (by linarith only [hp_ioo.2])
      have h2 : (1 - p) * c0uS.toReal ≤ (1 - plI.lo.toReal) * c0uS.toReal :=
        mul_le_mul_of_nonneg_right (by linarith only [hpI_box.1]) hnn
      linarith only [h1, h2, hm.2]
  have hpC1u_ge : p * m1 ≤ (DInterval.mul pC1u ⟨c1uS, c1uS⟩).hi.toReal := by
    dsimp [pC1u]
    split_ifs with hc_neg
    · have hm := DInterval.mem_mul (pt_mem plI.lo) (pt_mem c1uS)
      have hneg : c1uS.toReal < 0 := by
        have := (SInt.blt_iff_toReal_lt c1uS SInt.zero).mp hc_neg; rwa [SInt.toReal_zero] at this
      have h1 : p * m1 ≤ p * c1uS.toReal := mul_le_mul_of_nonneg_left hc1u_ge hp_ioo.1.le
      have h2 : p * c1uS.toReal ≤ plI.lo.toReal * c1uS.toReal := by nlinarith only [hpI_box.1, hneg]
      linarith only [h1, h2, hm.2]
    · have hm := DInterval.mem_mul (pt_mem puI.hi) (pt_mem c1uS)
      have hnn : 0 ≤ c1uS.toReal := by
        by_contra hlt
        exact hc_neg ((SInt.blt_iff_toReal_lt c1uS SInt.zero).mpr (by rw [SInt.toReal_zero]; linarith only [hlt]))
      have h1 : p * m1 ≤ p * c1uS.toReal := mul_le_mul_of_nonneg_left hc1u_ge hp_ioo.1.le
      have h2 : p * c1uS.toReal ≤ puI.hi.toReal * c1uS.toReal :=
        mul_le_mul_of_nonneg_right hpI_box.2 hnn
      linarith only [h1, h2, hm.2]
  have hv12_lo : vlI.lo.toReal * (1 - 2 * vlI.lo.toReal) ≤ v * (1 - 2 * v) :=
    (v_one_sub_two_v_mem_Icc hvl_nn (hvh.trans hvh_q) ⟨hvl, le_rfl⟩).1
  have hv12_hi : v * (1 - 2 * v) ≤ vhI.hi.toReal * (1 - 2 * vhI.hi.toReal) :=
    (v_one_sub_two_v_mem_Icc (hvl_nn.trans hvl) hvh_q ⟨le_rfl, hvh⟩).2
  have hv3s_lo : 3 * vlI.lo.toReal * (s0.lo.toReal + s1.lo.toReal) ≤ 3 * v * (s0_r + s1_r) := by
    nlinarith only [mul_le_mul hvl (add_le_add hs0.1 hs1.1) (add_nonneg hs0_nn hs1_nn) (hvl_nn.trans hvl)]
  have hv3s_hi : 3 * v * (s0_r + s1_r) ≤ 3 * vhI.hi.toReal * (s0.hi.toReal + s1.hi.toReal) := by
    nlinarith only [mul_le_mul hvh (add_le_add hs0.2 hs1.2)
      (add_nonneg (hs0_nn.trans hs0.1) (hs1_nn.trans hs1.1)) ((hvl_nn.trans hvl).trans hvh)]
  have hbaseHi_m := DInterval.mem_add
    (DInterval.mem_mul (pt_mem vhI.hi)
      (DInterval.mem_sub (DInterval.mem_ofNat 1) (DInterval.mem_mulNat 2 (pt_mem vhI.hi))))
    (DInterval.mem_mul (DInterval.mem_mulNat 3 (pt_mem vhI.hi))
      (DInterval.mem_add (pt_mem s0.hi) (pt_mem s1.hi)))
  have hbaseLo_m := DInterval.mem_add
    (DInterval.mem_mul (pt_mem vlI.lo)
      (DInterval.mem_sub (DInterval.mem_ofNat 1) (DInterval.mem_mulNat 2 (pt_mem vlI.lo))))
    (DInterval.mem_mul (DInterval.mem_mulNat 3 (pt_mem vlI.lo))
      (DInterval.mem_add (pt_mem s0.lo) (pt_mem s1.lo)))
  rw [Nat.cast_one, Nat.cast_ofNat, Nat.cast_ofNat] at hbaseHi_m hbaseLo_m
  set rawHi := DInterval.add
    (DInterval.add
      (DInterval.add
        (DInterval.mul vhHi (DInterval.sub one (DInterval.mulNat 2 vhHi)))
        (DInterval.mul (DInterval.mulNat 3 vhHi) (DInterval.add ⟨s0.hi, s0.hi⟩ ⟨s1.hi, s1.hi⟩)))
      (DInterval.mul qC0u ⟨c0uS, c0uS⟩))
    (DInterval.mul pC1u ⟨c1uS, c1uS⟩)
  set rawHiPos := SInt.maxZero rawHi.hi
  set rhohS := SInt.min (DInterval.ofURat ⟨11, 10⟩).hi
    (DInterval.divPos ⟨rawHiPos, rawHiPos⟩ ⟨h3LoD.lo, h3LoD.lo⟩).hi
  have hrho_le_rhohS : thirdAbsoluteMoment P ≤ rhohS.toReal := by
    have hraw_hi : thirdAbsoluteMoment P * h ^ 3 ≤ rawHiPos.toReal := by
      rw [SInt.toReal_maxZero]
      refine le_trans ?_ (le_max_right 0 rawHi.hi.toReal)
      have hexact : rawHi.hi.toReal =
          (DInterval.add
            (DInterval.mul vhHi (DInterval.sub one (DInterval.mulNat 2 vhHi)))
            (DInterval.mul (DInterval.mulNat 3 vhHi)
              (DInterval.add ⟨s0.hi, s0.hi⟩ ⟨s1.hi, s1.hi⟩))).hi.toReal +
          (DInterval.mul qC0u ⟨c0uS, c0uS⟩).hi.toReal +
          (DInterval.mul pC1u ⟨c1uS, c1uS⟩).hi.toReal := by
        dsimp [rawHi]; simp only [DInterval.add, SInt.toReal_add]
      rw [hexact, rho_mul_signScaleH_cube_eq hP]
      linarith [hbaseHi_m.2, hv12_hi, hv3s_hi, hqC0u_ge, hpC1u_ge]
    dsimp [rhohS]; rw [SInt.toReal_min]
    refine le_min ?_ ?_
    · have hm := (DInterval.mem_ofURat (q := ⟨11, 10⟩) (by decide)).2
      unfold URat.toReal at hm; norm_num at hm; exact hρ_hi.trans hm
    · have hdiv_m := DInterval.mem_divPos hh3L_pg (pt_mem rawHiPos) (pt_mem h3LoD.lo)
      have h1 : thirdAbsoluteMoment P ≤ rawHiPos.toReal / h3LoD.lo.toReal := by
        rw [le_div_iff₀ hh3L_pos]
        exact (mul_le_mul_of_nonneg_left hh3L_le hP.thirdAbsoluteMoment_pos.le).trans hraw_hi
      exact h1.trans hdiv_m.2
  -- Midpoint `pm`, width `w`, `basePlanes`:
  set pm := (b.pL.toReal + b.pU.toReal) / 2
  set w := (b.pU.toReal - b.pL.toReal) / 2
  set pmI := DInterval.divNat (DInterval.add plI puI) 2
  set wI := DInterval.divNat (DInterval.sub puI plI) 2
  have hpmI : pmI.mem pm := DInterval.mem_divNat (DInterval.mem_add hplI hpuI) (by decide)
  have hwI : wI.mem w := DInterval.mem_divNat (DInterval.mem_sub hpuI hplI) (by decide)
  have hp_pm : |p - pm| ≤ w := by
    dsimp [pm, w]; rw [abs_le]; exact ⟨by linarith [hp_box.1], by linarith [hp_box.2]⟩
  set cxRho := DInterval.neg (DInterval.sub one pmI)
  set cyRho := pmI
  have hcxRho : cxRho.mem (-(1 - pm)) :=
    DInterval.mem_neg (by simpa [one] using DInterval.mem_sub (DInterval.mem_ofNat 1) hpmI)
  have hcyRho : cyRho.mem pm := hpmI
  set maxSumMag := SInt.max (SInt.absVal (SInt.add xlS ylS)) (SInt.absVal (SInt.add xhS yhS))
  set errRhoS := (DInterval.mul wI ⟨maxSumMag, maxSumMag⟩).hi
  have herrRho : |(p - pm) * (m0 + m1)| ≤ errRhoS.toReal := by
    have hsum_abs : |m0 + m1| ≤ maxSumMag.toReal := by
      dsimp [maxSumMag]
      simp only [SInt.toReal_max, SInt.toReal_absVal, SInt.toReal_add]
      rw [abs_le]
      exact ⟨by linarith [hm0_m.1, hm1_m.1, neg_abs_le (xlS.toReal + ylS.toReal),
                          le_max_left |xlS.toReal + ylS.toReal| |xhS.toReal + yhS.toReal|],
             by linarith [hm0_m.2, hm1_m.2, le_abs_self (xhS.toReal + yhS.toReal),
                          le_max_right |xlS.toReal + ylS.toReal| |xhS.toReal + yhS.toReal|]⟩
    have hm := DInterval.mem_mul hwI (pt_mem maxSumMag)
    rw [abs_mul]
    exact (mul_le_mul hp_pm hsum_abs (abs_nonneg _) (by dsimp [w]; linarith [hp_box.1, hp_box.2])).trans hm.2
  have hLrho_split : -(1 - p) * m0 + p * m1 = (-(1 - pm) * m0 + pm * m1) + (p - pm) * (m0 + m1) := by
    ring
  have hrho_id := rho_mul_signScaleH_cube_eq hP
  change thirdAbsoluteMoment P * h ^ 3 =
    v * (1 - 2 * v) + 3 * v * (s0_r + s1_r) - (1 - p) * m0 + p * m1 at hrho_id
  -- `offsetLoS`:
  set baseNorm := DInterval.add
    (DInterval.mul vlLo (DInterval.sub one (DInterval.mulNat 2 vlLo)))
    (DInterval.mul (DInterval.mulNat 3 vlLo) (DInterval.add ⟨s0.lo, s0.lo⟩ ⟨s1.lo, s1.lo⟩))
  set offsetLoS := SInt.sub baseNorm.lo errRhoS
  have hoffset_le : offsetLoS.toReal + (-(1 - pm) * m0 + pm * m1) ≤ thirdAbsoluteMoment P * h ^ 3 := by
    dsimp [offsetLoS]; rw [SInt.toReal_sub, hrho_id]
    obtain ⟨herr1, _⟩ := abs_le.mp herrRho
    linarith only [hbaseLo_m.1, hv12_lo, hv3s_lo, hLrho_split, herr1]
  -- `tlS` and `thS`:
  set tlS := (DInterval.sub
    (DInterval.sub (DInterval.mul ⟨rhoLoS, rhoLoS⟩ ⟨h3LoD.lo, h3LoD.lo⟩)
      (DInterval.mul vhHi (DInterval.sub one (DInterval.mulNat 2 vhHi))))
    (DInterval.mul (DInterval.mulNat 3 vhHi) (DInterval.add ⟨s0.hi, s0.hi⟩ ⟨s1.hi, s1.hi⟩))).lo
  set thS := (DInterval.sub
    (DInterval.sub (DInterval.mul ⟨rhohS, rhohS⟩ ⟨h3HiD.hi, h3HiD.hi⟩)
      (DInterval.mul vlLo (DInterval.sub one (DInterval.mulNat 2 vlLo))))
    (DInterval.mul (DInterval.mulNat 3 vlLo) (DInterval.add ⟨s0.lo, s0.lo⟩ ⟨s1.lo, s1.lo⟩))).hi
  set stripLoS := SInt.sub tlS errRhoS
  set stripHiS := SInt.add thS errRhoS
  have htl_le : tlS.toReal ≤ -(1 - p) * m0 + p * m1 := by
    have hm := DInterval.mem_sub
      (DInterval.mem_sub (DInterval.mem_mul (pt_mem rhoLoS) (pt_mem h3LoD.lo))
        (DInterval.mem_mul (pt_mem vhI.hi)
          (DInterval.mem_sub (DInterval.mem_ofNat 1) (DInterval.mem_mulNat 2 (pt_mem vhI.hi)))))
      (DInterval.mem_mul (DInterval.mem_mulNat 3 (pt_mem vhI.hi))
        (DInterval.mem_add (pt_mem s0.hi) (pt_mem s1.hi)))
    rw [Nat.cast_one, Nat.cast_ofNat, Nat.cast_ofNat] at hm
    have hprod : rhoLoS.toReal * h3LoD.lo.toReal ≤ thirdAbsoluteMoment P * h ^ 3 :=
      mul_le_mul hrho_lo hh3L_le hh3L_pos.le hP.thirdAbsoluteMoment_pos.le
    linarith [hm.1, hrho_id, hv12_hi, hv3s_hi]
  have hth_ge : -(1 - p) * m0 + p * m1 ≤ thS.toReal := by
    have hm := DInterval.mem_sub
      (DInterval.mem_sub (DInterval.mem_mul (pt_mem rhohS) (pt_mem h3HiD.hi))
        (DInterval.mem_mul (pt_mem vlI.lo)
          (DInterval.mem_sub (DInterval.mem_ofNat 1) (DInterval.mem_mulNat 2 (pt_mem vlI.lo)))))
      (DInterval.mem_mul (DInterval.mem_mulNat 3 (pt_mem vlI.lo))
        (DInterval.mem_add (pt_mem s0.lo) (pt_mem s1.lo)))
    rw [Nat.cast_one, Nat.cast_ofNat, Nat.cast_ofNat] at hm
    have hprod : thirdAbsoluteMoment P * h ^ 3 ≤ rhohS.toReal * h3HiD.hi.toReal :=
      mul_le_mul hrho_le_rhohS hh3_hi (pow_nonneg (signScaleH_pos hP).le 3)
        (hP.thirdAbsoluteMoment_pos.le.trans hrho_le_rhohS)
    linarith [hm.2, hrho_id, hv12_lo, hv3s_lo]
  set basePlanes : List (DInterval × DInterval × DInterval) :=
    [ (cxRho, cyRho, ⟨stripHiS, stripHiS⟩)
    , (DInterval.neg cxRho, DInterval.neg cyRho, ⟨SInt.negate stripLoS, SInt.negate stripLoS⟩) ]
  have hbase_valid : PlaneListValid m0 m1 basePlanes := by
    intro pl hpl
    obtain ⟨herr1, herr2⟩ := abs_le.mp herrRho
    rcases List.mem_cons.mp hpl with rfl | hpl2
    · refine ⟨-(1 - pm), pm, stripHiS.toReal, hcxRho, hcyRho, pt_mem stripHiS, ?_⟩
      dsimp [stripHiS]; rw [SInt.toReal_add]
      linarith [hth_ge, hLrho_split]
    · rcases List.mem_singleton.mp hpl2 with rfl
      refine ⟨1 - pm, -pm, (SInt.negate stripLoS).toReal, ?_, DInterval.mem_neg hcyRho,
        pt_mem (SInt.negate stripLoS), ?_⟩
      · simpa using DInterval.mem_neg hcxRho
      · dsimp [stripLoS]; rw [SInt.toReal_negate, SInt.toReal_sub]
        linarith [htl_le, hLrho_split]
  clear_value tlS thS rhohS rawHiPos rawHi qC0u pC1u
  -- Optional 3rd defect half-plane:
  refine ⟨hm0_m, hm1_m, hcxRho, hcyRho, hoffset_le, ?_⟩
  set l0D := SInt.max a0lS (DInterval.divPos ⟨s0.lo, s0.lo⟩ ⟨o0S, o0S⟩).lo
  set l1D := (DInterval.divPos ⟨s1.lo, s1.lo⟩ ⟨o1S, o1S⟩).lo
  set plLo : DInterval := ⟨plI.lo, plI.lo⟩
  set qLo := DInterval.sub one ⟨puI.hi, puI.hi⟩
  set ssLo : DInterval := ⟨sigma10DI.lo, sigma10DI.lo⟩
  set c0D := DInterval.sub
    (DInterval.mul (DInterval.mulNat 3 plLo) (DInterval.add ssLo (DInterval.ofNat 3)))
    (DInterval.mulNat 6 ⟨a0S, a0S⟩)
  set c1D := DInterval.sub
    (DInterval.mul (DInterval.mulNat 3 qLo) (DInterval.add ssLo one))
    (DInterval.mulNat 6 ⟨a1S, a1S⟩)
  cases hinw : inwardMinDI l0D a0S l1D a1S dS with
  | none => dsimp only; exact hbase_valid
  | some inwMin =>
    change PlaneListValid m0 m1
      (if SInt.ble SInt.zero inwMin && SInt.ble SInt.zero c0D.lo && SInt.ble SInt.zero c1D.lo then
        let coBin : Coeffs5DI :=
          ⟨DInterval.zero, DInterval.sub ssLo one,
           DInterval.sub (DInterval.neg (DInterval.mulNat 3 ssLo)) (DInterval.ofNat 3),
           DInterval.add (DInterval.mulNat 4 ssLo) (DInterval.ofNat 10),
           DInterval.sub (DInterval.neg (DInterval.mulNat 2 ssLo)) (DInterval.ofNat 6)⟩
        let (binLoRaw, _) := bernstein4BoundsDI coBin plLo ⟨puI.hi, puI.hi⟩
        let binLo := SInt.maxZero binLoRaw
        let baseDef := DInterval.add
          (DInterval.add
            (DInterval.add ⟨binLo, binLo⟩
              (DInterval.mul (DInterval.mulNat 6 vlLo) ⟨inwMin, inwMin⟩))
            (DInterval.mul (DInterval.mul qLo ⟨s0.lo, s0.lo⟩) c0D))
          (DInterval.mul (DInterval.mul plLo ⟨s1.lo, s1.lo⟩) c1D)
        let axD := DInterval.mul (DInterval.neg (DInterval.add ssLo one)) (DInterval.sub one pmI)
        let byD := DInterval.mul (DInterval.sub ssLo one) pmI
        let maxM0 := SInt.max (SInt.absVal xlS) (SInt.absVal xhS)
        let maxM1 := SInt.max (SInt.absVal ylS) (SInt.absVal yhS)
        let errD := DInterval.add
          (DInterval.mul (DInterval.mul (DInterval.add ssLo one) wI) ⟨maxM0, maxM0⟩)
          (DInterval.mul (DInterval.mul (DInterval.sub ssLo one) wI) ⟨maxM1, maxM1⟩)
        let upperD := DInterval.add
          (DInterval.sub (DInterval.mul ⟨dCapS, dCapS⟩ ⟨h3HiD.hi, h3HiD.hi⟩) ⟨baseDef.lo, baseDef.lo⟩)
          ⟨errD.hi, errD.hi⟩
        basePlanes ++ [(axD, byD, ⟨upperD.hi, upperD.hi⟩)]
      else basePlanes)
    split_ifs with hcond
    · dsimp (config := { iota := false }) only
      set coBin : Coeffs5DI :=
        ⟨DInterval.zero, DInterval.sub ssLo one,
         DInterval.sub (DInterval.neg (DInterval.mulNat 3 ssLo)) (DInterval.ofNat 3),
         DInterval.add (DInterval.mulNat 4 ssLo) (DInterval.ofNat 10),
         DInterval.sub (DInterval.neg (DInterval.mulNat 2 ssLo)) (DInterval.ofNat 6)⟩
      rcases hbin_eq : bernstein4BoundsDI coBin plLo ⟨puI.hi, puI.hi⟩ with ⟨binLoRaw, _⟩
      dsimp only
      refine PlaneListValid.append hbase_valid ?_
      intro pl hpl
      rcases List.mem_singleton.mp hpl with rfl
      simp only [Bool.and_eq_true] at hcond
      rcases hcond with ⟨⟨_, hc0_b⟩, hc1_b⟩
      set σ := sigma10DI.lo.toReal
      have hσ1 : 1 < σ := sigma10DI_lo_gt_one
      have hσ10 : σ ≤ Real.sqrt 10 := mem_sigma10DI.1
      have hhp_σ := hhp hσ10
      have hl0D_le : l0D.toReal ≤ a0 := by
        dsimp [l0D]; rw [SInt.toReal_max]
        refine max_le ha0_in.1 ?_
        have ho0_pg : (⟨o0S, o0S⟩ : DInterval).posGuard = true := (DInterval.posGuard_iff _).mpr ho0_pos
        have hm := DInterval.mem_divPos ho0_pg (pt_mem s0.lo) (pt_mem o0S)
        have hdiv : s0.lo.toReal / o0S.toReal ≤ a0 := by
          rw [div_le_iff₀ ho0_pos]
          have : s0_r ≤ o0S.toReal * a0 := by
            obtain ⟨hLR, _, _, _, _, _, _, _, _, _⟩ :=
              bounded_centered_measure_moments _ (Mixture.signNoises_centered hP).1 ho0_pos.le ha0_nn hbdd0
            exact hLR
          linarith only [hs0.1, this]
        exact hm.1.trans hdiv
      have hl1D_le : l1D.toReal ≤ a1 := by
        have ho1_pg : (⟨o1S, o1S⟩ : DInterval).posGuard = true := (DInterval.posGuard_iff _).mpr ho1_pos
        have hm := DInterval.mem_divPos ho1_pg (pt_mem s1.lo) (pt_mem o1S)
        have hdiv : s1.lo.toReal / o1S.toReal ≤ a1 := by
          rw [div_le_iff₀ ho1_pos]
          have : s1_r ≤ a1 * o1S.toReal := by
            obtain ⟨hLR, _, _, _, _, _, _, _, _, _⟩ :=
              bounded_centered_measure_moments _ (Mixture.signNoises_centered hP).2 ha1_nn ho1_pos.le hbdd1
            exact hLR
          linarith only [hs1.1, this]
        exact hm.1.trans hdiv
      obtain ⟨hinw_nn, hinw_le⟩ :=
        inwardMinDI_sound hinw ⟨hl0D_le, ha0_in.2⟩ ⟨hl1D_le, ha1_le⟩ ha_sum
      set binLo := SInt.maxZero binLoRaw
      have hbin_le : binLo.toReal ≤ bernoulliDefectSq σ p := by
        dsimp [binLo]; rw [SInt.toReal_maxZero]
        refine max_le (bernoulliDefectSq_sigma10Lo_nonneg_of_le_two_fifths hp_ioo.1.le
          (hp_box.2.trans hpU_25)) ?_
        have hss_m : ssLo.mem σ := ⟨le_rfl, le_rfl⟩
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
        rw [hbin_eq] at hbin_min
        refine (hbin_min p hpI_box).trans_eq ?_
        unfold bernoulliDefectSq; ring
      clear_value binLo coBin
      have hss_m : ssLo.mem σ := ⟨le_rfl, le_rfl⟩
      have hqLo_m : qLo.mem (1 - puI.hi.toReal) := by
        simpa [qLo, one] using DInterval.mem_sub (DInterval.mem_ofNat 1) (pt_mem puI.hi)
      have hc0D_m : c0D.mem (3 * plI.lo.toReal * (σ + 3) - 6 * a0S.toReal) := by
        have hm := DInterval.mem_sub
          (DInterval.mem_mul (DInterval.mem_mulNat 3 (pt_mem plI.lo))
            (DInterval.mem_add hss_m (DInterval.mem_ofNat 3)))
          (DInterval.mem_mulNat 6 (pt_mem a0S))
        push_cast at hm; exact hm
      have hc1D_m : c1D.mem (3 * (1 - puI.hi.toReal) * (σ + 1) - 6 * a1S.toReal) := by
        have hm := DInterval.mem_sub
          (DInterval.mem_mul (DInterval.mem_mulNat 3 hqLo_m)
            (DInterval.mem_add hss_m (DInterval.mem_ofNat 1)))
          (DInterval.mem_mulNat 6 (pt_mem a1S))
        push_cast at hm; exact hm
      have hc0D_nn : 0 ≤ c0D.lo.toReal := by
        have hb := (SInt.ble_iff_toReal_le SInt.zero c0D.lo).mp hc0_b; rwa [SInt.toReal_zero] at hb
      have hc1D_nn : 0 ≤ c1D.lo.toReal := by
        have hb := (SInt.ble_iff_toReal_le SInt.zero c1D.lo).mp hc1_b; rwa [SInt.toReal_zero] at hb
      set baseDef := DInterval.add
        (DInterval.add
          (DInterval.add ⟨binLo, binLo⟩
            (DInterval.mul (DInterval.mulNat 6 vlLo) ⟨inwMin, inwMin⟩))
          (DInterval.mul (DInterval.mul qLo ⟨s0.lo, s0.lo⟩) c0D))
        (DInterval.mul (DInterval.mul plLo ⟨s1.lo, s1.lo⟩) c1D)
      have hbaseDef_le : baseDef.lo.toReal ≤
          bernoulliDefectSq σ p + 6 * v * inwardConcaveF a0 a1 +
            (1 - p) * s0_r * (3 * p * (σ + 3) - 6 * a0) +
            p * s1_r * (3 * (1 - p) * (σ + 1) - 6 * a1) := by
        have hm := DInterval.mem_add
          (DInterval.mem_add
            (DInterval.mem_add (pt_mem binLo)
              (DInterval.mem_mul (DInterval.mem_mulNat 6 (pt_mem vlI.lo)) (pt_mem inwMin)))
            (DInterval.mem_mul (DInterval.mem_mul hqLo_m (pt_mem s0.lo)) hc0D_m))
          (DInterval.mem_mul (DInterval.mem_mul (pt_mem plI.lo) (pt_mem s1.lo)) hc1D_m)
        rw [Nat.cast_ofNat] at hm
        have hinw_t : 6 * vlI.lo.toReal * inwMin.toReal ≤ 6 * v * inwardConcaveF a0 a1 := by
          nlinarith only [mul_le_mul hvl hinw_le hinw_nn (hvl_nn.trans hvl)]
        have ht0 : (1 - puI.hi.toReal) * s0.lo.toReal * (3 * plI.lo.toReal * (σ + 3) - 6 * a0S.toReal) ≤
            (1 - p) * s0_r * (3 * p * (σ + 3) - 6 * a0) := by
          have hcoef : 3 * plI.lo.toReal * (σ + 3) - 6 * a0S.toReal ≤ 3 * p * (σ + 3) - 6 * a0 := by
            nlinarith only [hpI_box.1, ha0_in.2, hσ1]
          have hc_nn : 0 ≤ 3 * plI.lo.toReal * (σ + 3) - 6 * a0S.toReal := hc0D_nn.trans hc0D_m.1
          have h12 : (1 - puI.hi.toReal) * s0.lo.toReal ≤ (1 - p) * s0_r := by
            rcases le_or_gt 0 (1 - puI.hi.toReal) with hq0 | hqneg
            · exact mul_le_mul (by linarith only [hpI_box.2]) hs0.1 hs0_nn (by linarith only [hp_ioo.2])
            · exact (mul_nonpos_of_nonpos_of_nonneg hqneg.le hs0_nn).trans
                (mul_nonneg (by linarith only [hp_ioo.2]) (hs0_nn.trans hs0.1))
          exact mul_le_mul h12 hcoef hc_nn (mul_nonneg (by linarith only [hp_ioo.2]) (hs0_nn.trans hs0.1))
        have ht1 : plI.lo.toReal * s1.lo.toReal * (3 * (1 - puI.hi.toReal) * (σ + 1) - 6 * a1S.toReal) ≤
            p * s1_r * (3 * (1 - p) * (σ + 1) - 6 * a1) := by
          have hcoef : 3 * (1 - puI.hi.toReal) * (σ + 1) - 6 * a1S.toReal ≤
              3 * (1 - p) * (σ + 1) - 6 * a1 := by
            nlinarith only [hpI_box.2, ha1_le, hσ1]
          have hc_nn : 0 ≤ 3 * (1 - puI.hi.toReal) * (σ + 1) - 6 * a1S.toReal := hc1D_nn.trans hc1D_m.1
          have h12 : plI.lo.toReal * s1.lo.toReal ≤ p * s1_r := by
            rcases le_or_gt 0 plI.lo.toReal with hp0' | hpneg
            · exact mul_le_mul hpI_box.1 hs1.1 hs1_nn hp_ioo.1.le
            · exact (mul_nonpos_of_nonpos_of_nonneg hpneg.le hs1_nn).trans
                (mul_nonneg hp_ioo.1.le (hs1_nn.trans hs1.1))
          exact mul_le_mul h12 hcoef hc_nn (mul_nonneg hp_ioo.1.le (hs1_nn.trans hs1.1))
        linarith only [hm.1, hbin_le, hinw_t, ht0, ht1]
      clear_value baseDef
      set maxM0 := SInt.max (SInt.absVal xlS) (SInt.absVal xhS)
      set maxM1 := SInt.max (SInt.absVal ylS) (SInt.absVal yhS)
      set errD := DInterval.add
        (DInterval.mul (DInterval.mul (DInterval.add ssLo one) wI) ⟨maxM0, maxM0⟩)
        (DInterval.mul (DInterval.mul (DInterval.sub ssLo one) wI) ⟨maxM1, maxM1⟩)
      have herrD_ge : -((σ + 1) * (p - pm) * m0 + (σ - 1) * (p - pm) * m1) ≤ errD.hi.toReal := by
        have hm0_abs : |m0| ≤ maxM0.toReal := by
          dsimp [maxM0]; simp only [SInt.toReal_max, SInt.toReal_absVal]; rw [abs_le]
          exact ⟨by linarith [hm0_m.1, neg_abs_le xlS.toReal, le_max_left |xlS.toReal| |xhS.toReal|],
                 by linarith [hm0_m.2, le_abs_self xhS.toReal, le_max_right |xlS.toReal| |xhS.toReal|]⟩
        have hm1_abs : |m1| ≤ maxM1.toReal := by
          dsimp [maxM1]; simp only [SInt.toReal_max, SInt.toReal_absVal]; rw [abs_le]
          exact ⟨by linarith [hm1_m.1, neg_abs_le ylS.toReal, le_max_left |ylS.toReal| |yhS.toReal|],
                 by linarith [hm1_m.2, le_abs_self yhS.toReal, le_max_right |ylS.toReal| |yhS.toReal|]⟩
        have hm := DInterval.mem_add
          (DInterval.mem_mul
            (DInterval.mem_mul (by simpa [one] using DInterval.mem_add hss_m (DInterval.mem_ofNat 1)) hwI)
            (pt_mem maxM0))
          (DInterval.mem_mul
            (DInterval.mem_mul (by simpa [one] using DInterval.mem_sub hss_m (DInterval.mem_ofNat 1)) hwI)
            (pt_mem maxM1))
        have hw_nn : 0 ≤ w := by dsimp [w]; linarith [hp_box.1, hp_box.2]
        have he0 : |(σ + 1) * (p - pm) * m0| ≤ (σ + 1) * w * maxM0.toReal := by
          rw [abs_mul, abs_mul, abs_of_pos (by linarith)]
          exact mul_le_mul (mul_le_mul_of_nonneg_left hp_pm (by linarith)) hm0_abs
            (abs_nonneg m0) (by positivity)
        have he1 : |(σ - 1) * (p - pm) * m1| ≤ (σ - 1) * w * maxM1.toReal := by
          rw [abs_mul, abs_mul, abs_of_pos (by linarith)]
          exact mul_le_mul (mul_le_mul_of_nonneg_left hp_pm (by linarith)) hm1_abs
            (abs_nonneg m1) (by positivity)
        linarith [neg_abs_le ((σ + 1) * (p - pm) * m0), neg_abs_le ((σ - 1) * (p - pm) * m1),
                  he0, he1, hm.2]
      clear_value errD maxM0 maxM1
      set axD := DInterval.mul (DInterval.neg (DInterval.add ssLo one)) (DInterval.sub one pmI)
      set byD := DInterval.mul (DInterval.sub ssLo one) pmI
      set upperD := DInterval.add
        (DInterval.sub (DInterval.mul ⟨dCapS, dCapS⟩ ⟨h3HiD.hi, h3HiD.hi⟩) ⟨baseDef.lo, baseDef.lo⟩)
        ⟨errD.hi, errD.hi⟩
      refine ⟨-(σ + 1) * (1 - pm), (σ - 1) * pm, upperD.hi.toReal, ?_, ?_, pt_mem upperD.hi, ?_⟩
      · have hm := DInterval.mem_mul
          (DInterval.mem_neg (by simpa [one] using DInterval.mem_add hss_m (DInterval.mem_ofNat 1)))
          (by simpa [one] using DInterval.mem_sub (DInterval.mem_ofNat 1) hpmI)
        simpa [axD] using hm
      · have hm := DInterval.mem_mul
          (by simpa [one] using DInterval.mem_sub hss_m (DInterval.mem_ofNat 1)) hpmI
        simpa [byD] using hm
      · have hup_m := DInterval.mem_add
          (DInterval.mem_sub (DInterval.mem_mul (pt_mem dCapS) (pt_mem h3HiD.hi)) (pt_mem baseDef.lo))
          (pt_mem errD.hi)
        have hDh3 : supportGapDefect P * h ^ 3 ≤ dCapS.toReal * h3HiD.hi.toReal :=
          mul_le_mul hdDef_le hh3_hi (pow_nonneg (signScaleH_pos hP).le 3)
            (hP.supportGapDefect_nonneg.trans hdDef_le)
        have hsplit : -(σ + 1) * (1 - pm) * m0 + (σ - 1) * pm * m1 =
            (-(σ + 1) * (1 - p) * m0 + (σ - 1) * p * m1) -
              ((σ + 1) * (p - pm) * m0 + (σ - 1) * (p - pm) * m1) := by ring
        linarith [hup_m.2, hDh3, hhp_σ, hbaseDef_le, hsplit, herrD_ge]
    · exact hbase_valid

private theorem integrable_add_pt {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    Integrable (fun ω => f ω + g ω) μ := hf.add hg

private theorem bernstein4BoundsDI_sound_eq {c : Coeffs5DI} {ulI uhI : DInterval}
    {bLo : SInt} {baseB : Coeffs5SInt}
    (heq : bernstein4BoundsDI c ulI uhI = (bLo, baseB))
    {c0 c1 c2 c3 c4 ul uh : ℝ}
    (hc0 : c.c0.mem c0) (hc1 : c.c1.mem c1) (hc2 : c.c2.mem c2)
    (hc3 : c.c3.mem c3) (hc4 : c.c4.mem c4)
    (hul : ulI.mem ul) (huh : uhI.mem uh) :
    ∃ bReal : Fin 5 → ℝ,
      (∀ i : Fin 5, bReal i ≤ (baseB.get i.val).toReal) ∧
      (∀ t : ℝ, (∑ i : Fin 5, bReal i * bernsteinBasis 4 i.val t) =
        c0 + c1 * (ul + t * (uh - ul)) + c2 * (ul + t * (uh - ul)) ^ 2 +
          c3 * (ul + t * (uh - ul)) ^ 3 + c4 * (ul + t * (uh - ul)) ^ 4) := by
  obtain ⟨bReal, hb, hpoly, _⟩ := bernstein4BoundsDI_sound hc0 hc1 hc2 hc3 hc4 hul huh
  rw [heq] at hb
  exact ⟨bReal, fun i => (hb i).2, hpoly⟩

theorem leaf_quartic_bernstein_bound {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {k aa20 : Nat} (hk : k ≤ 5) (haa : 1 ≤ aa20)
    {H ul uh u : ℝ}
    (hku : 5 * (P (Ioi (0 : ℝ)) : ℝ) + signScaleH P * H = (k : ℝ) + u)
    {ulI uhI s0 s1 vInt : DInterval}
    {bkLo cumBkHi normLoS centHiS incLeftS incLipS gaussLipS o0S o1S a0S a1S : SInt}
    (hbk_nn : 0 ≤ bkLo.toReal) (hbk_le : bkLo.toReal ≤ signBinomWeight 5 (P (Ioi (0 : ℝ)) : ℝ) k)
    (hcum : (∑ j ∈ Finset.range (k + 1), signBinomWeight 5 (P (Ioi (0 : ℝ)) : ℝ) j) ≤ cumBkHi.toReal)
    (hnorm : normLoS.toReal ≤ gaussianCDF (((k : ℝ) + ul - 5 * (P (Ioi (0 : ℝ)) : ℝ)) /
      (Real.sqrt 5 * signScaleH P)))
    (hcent : (∑ j ∈ Finset.range (k + 1), signBinomWeight 5 (P (Ioi (0 : ℝ)) : ℝ) j) -
      gaussianCDF (((k : ℝ) + ul - 5 * (P (Ioi (0 : ℝ)) : ℝ)) /
        (Real.sqrt 5 * signScaleH P)) ≤ centHiS.toReal)
    (hinc_aff : (∑ j ∈ Finset.Ico (k + 1) 6,
      signBinomWeight 5 (P (Ioi (0 : ℝ)) : ℝ) j *
        (Mixture.pairedNoiseLaw (Mixture.negativeSignNoise P) (Mixture.positiveSignNoise P) 5).real
          {ω | commonNoiseSum 5 j (fun i => (ω i).1) (fun i => (ω i).2) ≤
            u - ((j : ℝ) - (k : ℝ))}) -
      gaussianCDF (((k : ℝ) + u - 5 * (P (Ioi (0 : ℝ)) : ℝ)) / (Real.sqrt 5 * signScaleH P)) ≤
      incLeftS.toReal -
        gaussianCDF (((k : ℝ) + ul - 5 * (P (Ioi (0 : ℝ)) : ℝ)) / (Real.sqrt 5 * signScaleH P)) +
        (incLipS.toReal - gaussLipS.toReal) * (u - ul))
    (hulI : ulI.mem ul) (huhI : uhI.mem uh) (hu : u ∈ Icc ul uh)
    (hs0 : s0.mem (∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P))
    (hs1 : s1.mem (∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P))
    (hvInt : vInt.mem (Mixture.signCountVariance P 5 k))
    (ho0_nn : 0 ≤ o0S.toReal) (ho1_nn : 0 ≤ o1S.toReal)
    (ha0S_nn : 0 ≤ a0S.toReal) (ha1S_nn : 0 ≤ a1S.toReal)
    (hbdd0S : ∀ᵐ x ∂Mixture.negativeSignNoise P, -o0S.toReal ≤ x ∧ x ≤ a0S.toReal)
    (hbdd1S : ∀ᵐ x ∂Mixture.positiveSignNoise P, -a1S.toReal ≤ x ∧ x ≤ o1S.toReal)
    (hdQ_pg : (DInterval.mul quarticKDI (DInterval.pow (DInterval.ofURat ⟨aa20, 20⟩) 4)).posGuard = true) :
    let aa := DInterval.ofURat ⟨aa20, 20⟩
    let denomQ := DInterval.mul quarticKDI (DInterval.pow aa 4)
    let o0 : DInterval := ⟨o0S, o0S⟩
    let o1 : DInterval := ⟨o1S, o1S⟩
    let a0Pt : DInterval := ⟨a0S, a0S⟩
    let a1Pt : DInterval := ⟨a1S, a1S⟩
    let massLo : DInterval := ⟨bkLo, bkLo⟩
    let baseB := buildLeafQuarticBaseBDI k ulI uhI s0 s1 vInt aa denomQ o0 o1 a0Pt a1Pt
      bkLo cumBkHi normLoS centHiS incLeftS incLipS gaussLipS
    let a_r := (⟨aa20, 20⟩ : URat).toReal
    let D_Q := outgoingQuarticK * a_r ^ 4
    let m0 := ∫ x : ℝ, x ^ 3 ∂Mixture.negativeSignNoise P
    let m1 := ∫ x : ℝ, x ^ 3 ∂Mixture.positiveSignNoise P
    let cx_r : Fin 5 → ℝ := fun i =>
      ((5 - k : ℕ) : ℝ) * bkLo.toReal *
        (a0S.toReal - o0S.toReal - 4 * (ul + (i.val : ℝ) / 4 * (uh - ul))) / D_Q
    let cy_r : Fin 5 → ℝ := fun i =>
      (k : ℝ) * bkLo.toReal *
        (o1S.toReal - a1S.toReal - 4 * (ul + (i.val : ℝ) / 4 * (uh - ul))) / D_Q
    ∃ (bReal : Fin 5 → ℝ) (t : ℝ),
      t ∈ Icc (0 : ℝ) 1 ∧
      (∀ i : Fin 5, bReal i ≤ (baseB.get i.val).toReal) ∧
      (∀ i : Fin 5,
        let phI := DInterval.add ulI (DInterval.divNat (DInterval.mulNat i.val (DInterval.sub uhI ulI)) 4)
        (DInterval.divPos
          (DInterval.mul (DInterval.mulNat (Nat.sub 5 k) massLo)
            (DInterval.sub (DInterval.sub a0Pt o0) (DInterval.mulNat 4 phI))) denomQ).mem (cx_r i) ∧
        (DInterval.divPos
          (DInterval.mul (DInterval.mulNat k massLo)
            (DInterval.sub (DInterval.sub o1 a1Pt) (DInterval.mulNat 4 phI))) denomQ).mem (cy_r i)) ∧
      rawSumCDF P 5 H - gaussianCDF (H / Real.sqrt 5) ≤
        ∑ i : Fin 5, (bReal i + cx_r i * m0 + cy_r i * m1) * bernsteinBasis 4 i.val t := by
  dsimp (config := { iota := false, proj := false }) only
  set one := DInterval.ofNat 1
  set aa := DInterval.ofURat ⟨aa20, 20⟩
  set denomQ := DInterval.mul quarticKDI (DInterval.pow aa 4)
  set driftS := SInt.sub incLipS gaussLipS
  set baseIntS := SInt.add (SInt.min (SInt.sub cumBkHi normLoS) centHiS) incLeftS
  set interI := DInterval.sub ⟨baseIntS, baseIntS⟩ (DInterval.mul ⟨driftS, driftS⟩ ulI)
  set massLo : DInterval := ⟨bkLo, bkLo⟩
  set j4 := DInterval.add
    (DInterval.mulNat (Nat.sub 5 k) (DInterval.sq s0))
    (DInterval.mulNat k (DInterval.sq s1))
  set suppCost := DInterval.add
    (DInterval.mulNat (Nat.sub 5 k) (DInterval.mul (DInterval.mul ⟨o0S, o0S⟩ ⟨a0S, a0S⟩) s0))
    (DInterval.mulNat k (DInterval.mul (DInterval.mul ⟨a1S, a1S⟩ ⟨o1S, o1S⟩) s1))
  set conc := concave4DI vInt aa
  set negMass := DInterval.neg massLo
  set sc0 := DInterval.add
    (DInterval.divPos
      (DInterval.mul negMass (DInterval.sub (DInterval.add conc (DInterval.mulNat 3 j4)) suppCost))
      denomQ) interI
  set sc1 := DInterval.add
    (DInterval.divPos
      (DInterval.mul negMass (DInterval.neg (DInterval.mulNat 2 (DInterval.pow aa 3))))
      denomQ) ⟨driftS, driftS⟩
  set sc2 := DInterval.divPos
    (DInterval.mul negMass (DInterval.sub (DInterval.mulNat 3 (DInterval.sq aa)) (DInterval.mulNat 6 vInt)))
    denomQ
  set sc4 := DInterval.divPos (DInterval.mul negMass (DInterval.neg one)) denomQ
  set p := (P (Ioi (0 : ℝ)) : ℝ)
  set s0_r := ∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P
  set s1_r := ∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P
  set m0 := ∫ x : ℝ, x ^ 3 ∂Mixture.negativeSignNoise P
  set m1 := ∫ x : ℝ, x ^ 3 ∂Mixture.positiveSignNoise P
  set m40 := ∫ x : ℝ, x ^ 4 ∂Mixture.negativeSignNoise P
  set m41 := ∫ x : ℝ, x ^ 4 ∂Mixture.positiveSignNoise P
  set V_k := Mixture.signCountVariance P 5 k
  set μ := Mixture.pairedNoiseLaw (Mixture.negativeSignNoise P) (Mixture.positiveSignNoise P) 5
  set W : (Fin 5 → ℝ × ℝ) → ℝ := fun ω => commonNoiseSum 5 k (fun i => (ω i).1) (fun i => (ω i).2)
  set a_r := (⟨aa20, 20⟩ : URat).toReal
  have ha_pos : 0 < a_r := by
    dsimp [a_r]; unfold URat.toReal
    have : (1 : ℝ) ≤ (aa20 : ℝ) := by exact_mod_cast haa
    positivity
  set D_Q := outgoingQuarticK * a_r ^ 4
  have hDQ_pos : 0 < D_Q := mul_pos outgoingQuarticK_pos (pow_pos ha_pos 4)
  -- Moments of `W_k` up to order 4:
  set A_max := max (max o0S.toReal a0S.toReal) (max a1S.toReal o1S.toReal)
  have hA_nn : 0 ≤ A_max := le_max_of_le_left (le_max_of_le_left ho0_nn)
  have hB0_abs : ∀ᵐ x ∂Mixture.negativeSignNoise P, |x| ≤ A_max := by
    filter_upwards [hbdd0S] with x hx
    exact abs_le.mpr ⟨by linarith [hx.1, le_max_left o0S.toReal a0S.toReal,
                                   le_max_left (max o0S.toReal a0S.toReal) (max a1S.toReal o1S.toReal)],
                      hx.2.trans ((le_max_right _ _).trans (le_max_left _ _))⟩
  have hB1_abs : ∀ᵐ x ∂Mixture.positiveSignNoise P, |x| ≤ A_max := by
    filter_upwards [hbdd1S] with x hx
    exact abs_le.mpr ⟨by linarith [hx.1, le_max_left a1S.toReal o1S.toReal,
                                   le_max_right (max o0S.toReal a0S.toReal) (max a1S.toReal o1S.toReal)],
                      hx.2.trans ((le_max_right _ _).trans (le_max_right _ _))⟩
  obtain ⟨hW_int, hW1, hW2, hW3, hW4⟩ := commonNoiseSum_moments_up_to_four
    (Mixture.negativeSignNoise P) (Mixture.positiveSignNoise P) hA_nn hB0_abs hB1_abs
    (Mixture.signNoises_centered hP).1 (Mixture.signNoises_centered hP).2 5 k hk
  change ∀ r : ℕ, Integrable (fun ω => W ω ^ r) μ at hW_int
  change (∫ ω, W ω ∂μ) = 0 at hW1
  change (∫ ω, W ω ^ 2 ∂μ) = V_k at hW2
  change (∫ ω, W ω ^ 3 ∂μ) = ((5 - k : ℕ) : ℝ) * m0 + (k : ℝ) * m1 at hW3
  change (∫ ω, W ω ^ 4 ∂μ) = ((5 - k : ℕ) : ℝ) * m40 + (k : ℝ) * m41 +
    3 * (V_k ^ 2 - ((5 - k : ℕ) : ℝ) * s0_r ^ 2 - (k : ℝ) * s1_r ^ 2) at hW4
  obtain ⟨_, _, _, _, _, _, _, _, _, hm40_le⟩ :=
    bounded_centered_measure_moments _ (Mixture.signNoises_centered hP).1 ho0_nn ha0S_nn hbdd0S
  obtain ⟨_, _, _, _, _, _, _, _, _, hm41_le⟩ :=
    bounded_centered_measure_moments _ (Mixture.signNoises_centered hP).2 ha1S_nn ho1_nn hbdd1S
  change m40 ≤ (a0S.toReal - o0S.toReal) * m0 + o0S.toReal * a0S.toReal * s0_r at hm40_le
  change m41 ≤ (o1S.toReal - a1S.toReal) * m1 + a1S.toReal * o1S.toReal * s1_r at hm41_le
  have hWm : Measurable W :=
    measurable_commonNoiseSum
      (fun i => measurable_fst.comp (measurable_pi_apply i))
      (fun i => measurable_snd.comp (measurable_pi_apply i)) k
  have hPout_ge := prob_gt_ge_outgoingQuartic (μ := μ) hWm (fun r _ => hW_int r) u ha_pos
  -- Exact integral of `outgoingQuarticG a_r (W ω - u)`:
  have hG_int_eq : (∫ ω, outgoingQuarticG a_r (W ω - u) ∂μ) =
      -(∫ ω, W ω ^ 4 ∂μ) + 4 * u * (∫ ω, W ω ^ 3 ∂μ) +
        (3 * a_r ^ 2 - 6 * u ^ 2) * (∫ ω, W ω ^ 2 ∂μ) +
        (-u ^ 4 + 3 * a_r ^ 2 * u ^ 2 - 2 * a_r ^ 3 * u) := by
    have hexp : (fun ω => outgoingQuarticG a_r (W ω - u)) =
        fun ω =>
          ((-1 : ℝ) * W ω ^ 4 + (4 * u) * W ω ^ 3) +
          ((3 * a_r ^ 2 - 6 * u ^ 2) * W ω ^ 2 +
            ((4 * u ^ 3 - 6 * a_r ^ 2 * u + 2 * a_r ^ 3) * W ω +
              (-u ^ 4 + 3 * a_r ^ 2 * u ^ 2 - 2 * a_r ^ 3 * u))) := by
      funext ω; unfold outgoingQuarticG; ring
    have hW1_i : Integrable W μ :=
      (hW_int 1).congr (Filter.Eventually.of_forall fun ω => pow_one (W ω))
    have hi4 : Integrable (fun ω => (-1 : ℝ) * W ω ^ 4) μ := (hW_int 4).const_mul (-1 : ℝ)
    have hi3 : Integrable (fun ω => (4 * u) * W ω ^ 3) μ := (hW_int 3).const_mul (4 * u)
    have hi2 : Integrable (fun ω => (3 * a_r ^ 2 - 6 * u ^ 2) * W ω ^ 2) μ :=
      (hW_int 2).const_mul (3 * a_r ^ 2 - 6 * u ^ 2)
    have hi1 : Integrable (fun ω => (4 * u ^ 3 - 6 * a_r ^ 2 * u + 2 * a_r ^ 3) * W ω) μ :=
      hW1_i.const_mul (4 * u ^ 3 - 6 * a_r ^ 2 * u + 2 * a_r ^ 3)
    have hi0 : Integrable (fun _ : Fin 5 → ℝ × ℝ => -u ^ 4 + 3 * a_r ^ 2 * u ^ 2 - 2 * a_r ^ 3 * u) μ :=
      integrable_const _
    rw [hexp, integral_add (integrable_add_pt hi4 hi3) (integrable_add_pt hi2 (integrable_add_pt hi1 hi0)),
        integral_add hi4 hi3, integral_add hi2 (integrable_add_pt hi1 hi0), integral_add hi1 hi0,
        integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
        hW1, integral_const, probReal_univ, one_smul]
    ring
  set J4_r := ((5 - k : ℕ) : ℝ) * s0_r ^ 2 + (k : ℝ) * s1_r ^ 2
  set supp_r := ((5 - k : ℕ) : ℝ) * (o0S.toReal * a0S.toReal * s0_r) +
    (k : ℝ) * (a1S.toReal * o1S.toReal * s1_r)
  set Q_num := ((3 * a_r ^ 2 * V_k - 3 * V_k ^ 2 + 3 * J4_r) - supp_r) +
    (-2 * a_r ^ 3) * u + (3 * a_r ^ 2 - 6 * V_k) * u ^ 2 + (-1) * u ^ 4 -
    ((5 - k : ℕ) : ℝ) * (a0S.toReal - o0S.toReal - 4 * u) * m0 -
    (k : ℝ) * (o1S.toReal - a1S.toReal - 4 * u) * m1
  have hQ_le_int : Q_num ≤ ∫ ω, outgoingQuarticG a_r (W ω - u) ∂μ := by
    rw [hG_int_eq, hW4, hW3, hW2]
    have hm0_t := mul_le_mul_of_nonneg_left hm40_le (Nat.cast_nonneg (5 - k))
    have hm1_t := mul_le_mul_of_nonneg_left hm41_le (Nat.cast_nonneg k)
    dsimp [Q_num, J4_r, supp_r]
    linarith
  have hQ_le_Pout : Q_num / D_Q ≤ μ.real {ω | u < W ω} :=
    (div_le_div_of_nonneg_right hQ_le_int hDQ_pos.le).trans hPout_ge
  have hloss_le : -signBinomWeight 5 p k * μ.real {ω | u < W ω} ≤ -bkLo.toReal * (Q_num / D_Q) := by
    rcases le_or_gt 0 (Q_num / D_Q) with hq0 | hqneg
    · have := mul_le_mul hbk_le hQ_le_Pout hq0 (hbk_nn.trans hbk_le)
      linarith
    · have h1 : -signBinomWeight 5 p k * μ.real {ω | u < W ω} ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) measureReal_nonneg
      have h2 : 0 ≤ -bkLo.toReal * (Q_num / D_Q) := by nlinarith
      exact h1.trans h2
  -- Combine count bound with incoming and centered binomial-Gaussian:
  have hraw_count := rawSumCDF_le_signCount_outgoing_incoming hP hk hku
  change rawSumCDF P 5 H ≤
    (∑ j ∈ Finset.range (k + 1), signBinomWeight 5 p j) -
    signBinomWeight 5 p k * μ.real {ω | u < W ω} +
    ∑ j ∈ Finset.Ico (k + 1) 6,
      signBinomWeight 5 p j *
        μ.real {ω | commonNoiseSum 5 j (fun i => (ω i).1) (fun i => (ω i).2) ≤
          u - ((j : ℝ) - (k : ℝ))} at hraw_count
  have hH_sr : H / Real.sqrt 5 = ((k : ℝ) + u - 5 * p) / (Real.sqrt 5 * signScaleH P) := by
    have hh_pos := signScaleH_pos hP
    have hs5 : (0 : ℝ) < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
    field_simp [hh_pos.ne', hs5.ne']
    linarith [hku]
  have hbase_le : (∑ j ∈ Finset.range (k + 1), signBinomWeight 5 p j) -
      gaussianCDF (((k : ℝ) + ul - 5 * p) / (Real.sqrt 5 * signScaleH P)) ≤
      (SInt.min (SInt.sub cumBkHi normLoS) centHiS).toReal := by
    rw [SInt.toReal_min, SInt.toReal_sub]
    exact le_min (by linarith [hcum, hnorm]) hcent
  have hdiff_poly :
      rawSumCDF P 5 H - gaussianCDF (H / Real.sqrt 5) ≤
        ((-bkLo.toReal * ((3 * a_r ^ 2 * V_k - 3 * V_k ^ 2 + 3 * J4_r) - supp_r) / D_Q +
            (baseIntS.toReal - driftS.toReal * ul)) +
          (-bkLo.toReal * (-2 * a_r ^ 3) / D_Q + driftS.toReal) * u +
          (-bkLo.toReal * (3 * a_r ^ 2 - 6 * V_k) / D_Q) * u ^ 2 +
          0 * u ^ 3 +
          (-bkLo.toReal * (-1) / D_Q) * u ^ 4) +
        (((5 - k : ℕ) : ℝ) * bkLo.toReal * (a0S.toReal - o0S.toReal - 4 * u) / D_Q) * m0 +
        ((k : ℝ) * bkLo.toReal * (o1S.toReal - a1S.toReal - 4 * u) / D_Q) * m1 := by
    rw [hH_sr]
    have hb_eq : baseIntS.toReal =
        (SInt.min (SInt.sub cumBkHi normLoS) centHiS).toReal + incLeftS.toReal :=
      SInt.toReal_add _ _
    have hdr_eq : driftS.toReal = incLipS.toReal - gaussLipS.toReal := SInt.toReal_sub _ _
    have hrhs :
        ((-bkLo.toReal * ((3 * a_r ^ 2 * V_k - 3 * V_k ^ 2 + 3 * J4_r) - supp_r) / D_Q +
            (baseIntS.toReal - driftS.toReal * ul)) +
          (-bkLo.toReal * (-2 * a_r ^ 3) / D_Q + driftS.toReal) * u +
          (-bkLo.toReal * (3 * a_r ^ 2 - 6 * V_k) / D_Q) * u ^ 2 +
          0 * u ^ 3 +
          (-bkLo.toReal * (-1) / D_Q) * u ^ 4) +
        (((5 - k : ℕ) : ℝ) * bkLo.toReal * (a0S.toReal - o0S.toReal - 4 * u) / D_Q) * m0 +
        ((k : ℝ) * bkLo.toReal * (o1S.toReal - a1S.toReal - 4 * u) / D_Q) * m1 =
        -bkLo.toReal * (Q_num / D_Q) +
          ((SInt.min (SInt.sub cumBkHi normLoS) centHiS).toReal +
            incLeftS.toReal + (incLipS.toReal - gaussLipS.toReal) * (u - ul)) := by
      rw [hb_eq, hdr_eq]; dsimp [Q_num]; field_simp [hDQ_pos.ne']; ring
    rw [hrhs]
    linarith only [hraw_count, hloss_le, hinc_aff, hbase_le]
  -- Interval enclosures of `sc0, sc1, sc2, sc3, sc4` and `cxI, cyI`:
  have haa_m : aa.mem a_r := DInterval.mem_ofURat rfl
  have hdQ_m : denomQ.mem D_Q := DInterval.mem_mul mem_quarticKDI (DInterval.mem_pow haa_m 4)
  have hnegM_m : negMass.mem (-bkLo.toReal) := DInterval.mem_neg (pt_mem bkLo)
  have hconc_m : conc.mem (3 * a_r ^ 2 * V_k - 3 * V_k ^ 2) :=
    concave4DI_sound hvInt haa_m
  have hj4_m : j4.mem J4_r :=
    DInterval.mem_add (DInterval.mem_mulNat (5 - k) (DInterval.mem_sq hs0))
      (DInterval.mem_mulNat k (DInterval.mem_sq hs1))
  have hsupp_m : suppCost.mem supp_r :=
    DInterval.mem_add
      (DInterval.mem_mulNat (5 - k)
        (DInterval.mem_mul (DInterval.mem_mul (pt_mem o0S) (pt_mem a0S)) hs0))
      (DInterval.mem_mulNat k
        (DInterval.mem_mul (DInterval.mem_mul (pt_mem a1S) (pt_mem o1S)) hs1))
  have hinter_m : interI.mem (baseIntS.toReal - driftS.toReal * ul) :=
    DInterval.mem_sub (pt_mem baseIntS) (DInterval.mem_mul (pt_mem driftS) hulI)
  have hsc0_m : sc0.mem (-bkLo.toReal * ((3 * a_r ^ 2 * V_k - 3 * V_k ^ 2 + 3 * J4_r) - supp_r) / D_Q +
      (baseIntS.toReal - driftS.toReal * ul)) := DInterval.mem_add
    (DInterval.mem_divPos hdQ_pg
      (DInterval.mem_mul hnegM_m
        (DInterval.mem_sub (DInterval.mem_add hconc_m (by simpa using DInterval.mem_mulNat 3 hj4_m))
          hsupp_m)) hdQ_m) hinter_m
  have hsc1_m : sc1.mem (-bkLo.toReal * (-2 * a_r ^ 3) / D_Q + driftS.toReal) := DInterval.mem_add
    (DInterval.mem_divPos hdQ_pg
      (DInterval.mem_mul hnegM_m
        (by convert DInterval.mem_neg (DInterval.mem_mulNat 2 (DInterval.mem_pow haa_m 3)) using 1
            push_cast; ring))
      hdQ_m) (pt_mem driftS)
  have hsc2_m : sc2.mem (-bkLo.toReal * (3 * a_r ^ 2 - 6 * V_k) / D_Q) := DInterval.mem_divPos hdQ_pg
    (DInterval.mem_mul hnegM_m
      (DInterval.mem_sub (by simpa using DInterval.mem_mulNat 3 (DInterval.mem_sq haa_m))
        (by simpa using DInterval.mem_mulNat 6 hvInt))) hdQ_m
  have hsc4_m : sc4.mem (-bkLo.toReal * (-1) / D_Q) := DInterval.mem_divPos hdQ_pg
    (DInterval.mem_mul hnegM_m
      (by simpa using DInterval.mem_neg (DInterval.mem_ofNat 1))) hdQ_m
  rcases hbern_eq : bernstein4BoundsDI ⟨sc0, sc1, sc2, DInterval.zero, sc4⟩ ulI uhI with ⟨bLo, baseB⟩
  have hbb_eq : buildLeafQuarticBaseBDI k ulI uhI s0 s1 vInt aa denomQ
      ⟨o0S, o0S⟩ ⟨o1S, o1S⟩ ⟨a0S, a0S⟩ ⟨a1S, a1S⟩
      bkLo cumBkHi normLoS centHiS incLeftS incLipS gaussLipS = baseB := by
    unfold buildLeafQuarticBaseBDI
    dsimp (config := { iota := false, proj := false }) only
    rw [hbern_eq]
  rw [hbb_eq]
  obtain ⟨bReal, hb_bnds, hpoly_id⟩ := bernstein4BoundsDI_sound_eq hbern_eq
    hsc0_m hsc1_m hsc2_m DInterval.mem_zero hsc4_m hulI huhI
  -- Choose unit parameter `t ∈ [0, 1]` with `ul + t * (uh - ul) = u`:
  have ht_exists : ∃ t : ℝ, t ∈ Icc (0 : ℝ) 1 ∧ ul + t * (uh - ul) = u := by
    rcases eq_or_lt_of_le (hu.1.trans hu.2) with heq | hlt
    · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by linarith [hu.1, hu.2]⟩
    · have hpos : 0 < uh - ul := sub_pos.mpr hlt
      exact ⟨(u - ul) / (uh - ul),
        ⟨div_nonneg (sub_nonneg.mpr hu.1) hpos.le, (div_le_one hpos).mpr (by linarith [hu.2])⟩,
        by field_simp [hpos.ne']; ring⟩
  obtain ⟨t, ht_mem, htu⟩ := ht_exists
  refine ⟨bReal, t, ht_mem, hb_bnds, ?_, ?_⟩
  · intro i
    set ph_r := ul + (i.val : ℝ) / 4 * (uh - ul)
    have hph_m : (DInterval.add ulI (DInterval.divNat
        (DInterval.mulNat i.val (DInterval.sub uhI ulI)) 4)).mem ph_r := by
      have hm := DInterval.mem_add hulI
        (DInterval.mem_divNat (DInterval.mem_mulNat i.val (DInterval.mem_sub huhI hulI))
          (by decide : 1 ≤ 4))
      convert hm using 1; push_cast; ring
    refine ⟨?_, ?_⟩
    · have hm := DInterval.mem_divPos hdQ_pg
        (DInterval.mem_mul (DInterval.mem_mulNat (5 - k) (pt_mem bkLo))
          (DInterval.mem_sub (DInterval.mem_sub (pt_mem a0S) (pt_mem o0S))
            (by simpa using DInterval.mem_mulNat 4 hph_m))) hdQ_m
      simpa [mul_assoc] using hm
    · have hm := DInterval.mem_divPos hdQ_pg
        (DInterval.mem_mul (DInterval.mem_mulNat k (pt_mem bkLo))
          (DInterval.mem_sub (DInterval.mem_sub (pt_mem o1S) (pt_mem a1S))
            (by simpa using DInterval.mem_mulNat 4 hph_m))) hdQ_m
      simpa [mul_assoc] using hm
  · have hcx_sum := bernstein4_affine_sum
      (((5 - k : ℕ) : ℝ) * bkLo.toReal * (a0S.toReal - o0S.toReal) / D_Q)
      (-4 * (((5 - k : ℕ) : ℝ) * bkLo.toReal) / D_Q) ul uh t
    have hcy_sum := bernstein4_affine_sum
      ((k : ℝ) * bkLo.toReal * (o1S.toReal - a1S.toReal) / D_Q)
      (-4 * ((k : ℝ) * bkLo.toReal) / D_Q) ul uh t
    have hpoly_t := hpoly_id t
    rw [htu] at hpoly_t hcx_sum hcy_sum
    have hsum_split :
        (∑ i : Fin 5,
          (bReal i +
            (((5 - k : ℕ) : ℝ) * bkLo.toReal *
              (a0S.toReal - o0S.toReal - 4 * (ul + (i.val : ℝ) / 4 * (uh - ul))) / D_Q) * m0 +
            ((k : ℝ) * bkLo.toReal *
              (o1S.toReal - a1S.toReal - 4 * (ul + (i.val : ℝ) / 4 * (uh - ul))) / D_Q) * m1) *
          bernsteinBasis 4 i.val t) =
        (∑ i : Fin 5, bReal i * bernsteinBasis 4 i.val t) +
        (∑ i : Fin 5,
          (((5 - k : ℕ) : ℝ) * bkLo.toReal * (a0S.toReal - o0S.toReal) / D_Q +
            (-4 * (((5 - k : ℕ) : ℝ) * bkLo.toReal) / D_Q) *
              (ul + (i.val : ℝ) / 4 * (uh - ul))) * bernsteinBasis 4 i.val t) * m0 +
        (∑ i : Fin 5,
          ((k : ℝ) * bkLo.toReal * (o1S.toReal - a1S.toReal) / D_Q +
            (-4 * ((k : ℝ) * bkLo.toReal) / D_Q) *
              (ul + (i.val : ℝ) / 4 * (uh - ul))) * bernsteinBasis 4 i.val t) * m1 := by
      rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      field_simp [hDQ_pos.ne']; ring
    rw [hsum_split, hpoly_t, hcx_sum, hcy_sum]
    refine hdiff_poly.trans_eq ?_
    field_simp [hDQ_pos.ne']; ring

theorem checkNormPiece5_sound_false
    {k : Nat} {m0Box m1Box : DInterval}
    {planesP : List (DInterval × DInterval × DInterval)}
    {baseB : Coeffs5SInt} {ulI uhI massLo a0Pt o0 a1Pt o1 denomQ sq5Hi capDI cDen cxRho cyRho : DInterval}
    {rhoLoS offsetLoS : SInt} {dw : DualWeights5}
    {m0 m1 sq5_r cap_r : ℝ} {bReal cx_r cy_r : Fin 5 → ℝ}
    (hok : checkNormPiece5 k false m0Box m1Box planesP baseB ulI uhI massLo a0Pt o0 a1Pt o1 denomQ
             sq5Hi capDI rhoLoS offsetLoS cDen cxRho cyRho dw = true)
    (hm0 : m0Box.mem m0) (hm1 : m1Box.mem m1) (hpl : PlaneListValid m0 m1 planesP)
    (hsq5_nn : 0 ≤ sq5_r) (hsq5 : sq5Hi.mem sq5_r) (hcap : capDI.mem cap_r)
    (hb : ∀ i : Fin 5, bReal i ≤ (baseB.get i.val).toReal)
    (hcxy : ∀ i : Fin 5,
      let phI := DInterval.add ulI (DInterval.divNat (DInterval.mulNat i.val (DInterval.sub uhI ulI)) 4)
      (DInterval.divPos
        (DInterval.mul (DInterval.mulNat (Nat.sub 5 k) massLo)
          (DInterval.sub (DInterval.sub a0Pt o0) (DInterval.mulNat 4 phI))) denomQ).mem (cx_r i) ∧
      (DInterval.divPos
        (DInterval.mul (DInterval.mulNat k massLo)
          (DInterval.sub (DInterval.sub o1 a1Pt) (DInterval.mulNat 4 phI))) denomQ).mem (cy_r i)) :
    ∀ i : Fin 5, sq5_r * (bReal i + cx_r i * m0 + cy_r i * m1) - cap_r * rhoLoS.toReal ≤ 0 := by
  unfold checkNormPiece5 at hok
  simp only [Bool.not_false, ↓reduceIte, Bool.and_eq_true] at hok
  rcases hok with ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩
  intro i
  have hi_ok :
      (let phI := DInterval.add ulI (DInterval.divNat (DInterval.mulNat i.val (DInterval.sub uhI ulI)) 4)
       let cxI := DInterval.divPos
         (DInterval.mul (DInterval.mulNat (Nat.sub 5 k) massLo)
           (DInterval.sub (DInterval.sub a0Pt o0) (DInterval.mulNat 4 phI))) denomQ
       let cyI := DInterval.divPos
         (DInterval.mul (DInterval.mulNat k massLo)
           (DInterval.sub (DInterval.sub o1 a1Pt) (DInterval.mulNat 4 phI))) denomQ
       let basePt : DInterval := ⟨baseB.get i.val, baseB.get i.val⟩
       let b1 := (DInterval.sub (DInterval.mul sq5Hi basePt) (DInterval.mul capDI ⟨rhoLoS, rhoLoS⟩)).hi
       let ub := evalDualLinearHiDI m0Box m1Box planesP b1
         (DInterval.mul sq5Hi cxI) (DInterval.mul sq5Hi cyI) (dw.get i.val)
       SInt.ble ub SInt.zero) = true := by
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
  dsimp only at hi_ok
  obtain ⟨hcxi, hcyi⟩ := hcxy i
  have hb1_m := DInterval.mem_sub
    (DInterval.mem_mul hsq5 (pt_mem (baseB.get i.val)))
    (DInterval.mem_mul hcap (pt_mem rhoLoS))
  have hdual := evalDualLinearHiDI_sound hm0 hm1 hpl
    (DInterval.mem_mul hsq5 hcxi) (DInterval.mem_mul hsq5 hcyi)
    (bS := (DInterval.sub (DInterval.mul sq5Hi ⟨baseB.get i.val, baseB.get i.val⟩)
      (DInterval.mul capDI ⟨rhoLoS, rhoLoS⟩)).hi)
    (ws := dw.get i.val)
  have hub_le := (SInt.ble_iff_toReal_le _ SInt.zero).mp hi_ok
  rw [SInt.toReal_zero] at hub_le
  have hbi_le := mul_le_mul_of_nonneg_left (hb i) hsq5_nn
  linarith [hb1_m.2, hdual, hub_le, hbi_le]

theorem checkNormPiece5_sound_true
    {k : Nat} {m0Box m1Box : DInterval}
    {planesP : List (DInterval × DInterval × DInterval)}
    {baseB : Coeffs5SInt} {ulI uhI massLo a0Pt o0 a1Pt o1 denomQ sq5Hi capDI cDen cxRho cyRho : DInterval}
    {rhoLoS offsetLoS : SInt} {dw : DualWeights5}
    {m0 m1 sq5_r c_r cx0_r cy0_r : ℝ} {bReal cx_r cy_r : Fin 5 → ℝ}
    (hok : checkNormPiece5 k true m0Box m1Box planesP baseB ulI uhI massLo a0Pt o0 a1Pt o1 denomQ
             sq5Hi capDI rhoLoS offsetLoS cDen cxRho cyRho dw = true)
    (hm0 : m0Box.mem m0) (hm1 : m1Box.mem m1) (hpl : PlaneListValid m0 m1 planesP)
    (hsq5_nn : 0 ≤ sq5_r) (hsq5 : sq5Hi.mem sq5_r) (hcDen : cDen.mem c_r)
    (hcxRho : cxRho.mem cx0_r) (hcyRho : cyRho.mem cy0_r)
    (hb : ∀ i : Fin 5, bReal i ≤ (baseB.get i.val).toReal)
    (hcxy : ∀ i : Fin 5,
      let phI := DInterval.add ulI (DInterval.divNat (DInterval.mulNat i.val (DInterval.sub uhI ulI)) 4)
      (DInterval.divPos
        (DInterval.mul (DInterval.mulNat (Nat.sub 5 k) massLo)
          (DInterval.sub (DInterval.sub a0Pt o0) (DInterval.mulNat 4 phI))) denomQ).mem (cx_r i) ∧
      (DInterval.divPos
        (DInterval.mul (DInterval.mulNat k massLo)
          (DInterval.sub (DInterval.sub o1 a1Pt) (DInterval.mulNat 4 phI))) denomQ).mem (cy_r i)) :
    ∀ i : Fin 5,
      sq5_r * (bReal i + cx_r i * m0 + cy_r i * m1) -
        c_r * (offsetLoS.toReal + cx0_r * m0 + cy0_r * m1) ≤ 0 := by
  unfold checkNormPiece5 at hok
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hok
  rcases hok with ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩
  intro i
  have hi_ok :
      (let phI := DInterval.add ulI (DInterval.divNat (DInterval.mulNat i.val (DInterval.sub uhI ulI)) 4)
       let cxI := DInterval.divPos
         (DInterval.mul (DInterval.mulNat (Nat.sub 5 k) massLo)
           (DInterval.sub (DInterval.sub a0Pt o0) (DInterval.mulNat 4 phI))) denomQ
       let cyI := DInterval.divPos
         (DInterval.mul (DInterval.mulNat k massLo)
           (DInterval.sub (DInterval.sub o1 a1Pt) (DInterval.mulNat 4 phI))) denomQ
       let basePt : DInterval := ⟨baseB.get i.val, baseB.get i.val⟩
       let b2 := (DInterval.sub (DInterval.mul sq5Hi basePt) (DInterval.mul cDen ⟨offsetLoS, offsetLoS⟩)).hi
       let ub := evalDualLinearHiDI m0Box m1Box planesP b2
         (DInterval.sub (DInterval.mul sq5Hi cxI) (DInterval.mul cDen cxRho))
         (DInterval.sub (DInterval.mul sq5Hi cyI) (DInterval.mul cDen cyRho)) (dw.get i.val)
       SInt.ble ub SInt.zero) = true := by
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
  dsimp only at hi_ok
  obtain ⟨hcxi, hcyi⟩ := hcxy i
  have hb2_m := DInterval.mem_sub
    (DInterval.mem_mul hsq5 (pt_mem (baseB.get i.val)))
    (DInterval.mem_mul hcDen (pt_mem offsetLoS))
  have hdual := evalDualLinearHiDI_sound hm0 hm1 hpl
    (DInterval.mem_sub (DInterval.mem_mul hsq5 hcxi) (DInterval.mem_mul hcDen hcxRho))
    (DInterval.mem_sub (DInterval.mem_mul hsq5 hcyi) (DInterval.mem_mul hcDen hcyRho))
    (bS := (DInterval.sub (DInterval.mul sq5Hi ⟨baseB.get i.val, baseB.get i.val⟩)
      (DInterval.mul cDen ⟨offsetLoS, offsetLoS⟩)).hi)
    (ws := dw.get i.val)
  have hub_le := (SInt.ble_iff_toReal_le _ SInt.zero).mp hi_ok
  rw [SInt.toReal_zero] at hub_le
  have hbi_le := mul_le_mul_of_nonneg_left (hb i) hsq5_nn
  linarith [hb2_m.2, hdual, hub_le, hbi_le]

/-! ## 6. Leaf, Split, Tree, and Forest Soundness Theorems -/

attribute [local irreducible]
  bernstein4BoundsDI
  buildLeafPlanesDI buildLeafQuarticBaseBDI
  binom5TermDI binom5MassBoundsDI binom5CumHiAux
  inwardMinDI applySharpCutsDI
  incomingPerCount5DI normalLowerDI centeredBinomGauss5DI
  quadraticCapPanel039DI
  boundedCubicLoDI cubicUpperHiDI
  checkDualEmptyDI evalDualLinearHiDI
  checkNormPiece5
  concave4DI
  sigma10DI sqrt5DI quarticKDI
  DInterval.mul DInterval.divPos DInterval.invPos DInterval.sq DInterval.pow
  DInterval.mulNat DInterval.divNat DInterval.sqrtChecked
  DInterval.ofURat DInterval.ofSRat DInterval.hullURat
  DInterval.add DInterval.sub DInterval.neg DInterval.ofNat DInterval.posGuard
  SInt.add SInt.sub SInt.min SInt.max SInt.maxZero SInt.negate SInt.absVal SInt.ble SInt.blt

private theorem checkLeafStage4ModeDI_sound {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {H u a0 a1 : ℝ}
    (hρ_hi : thirdAbsoluteMoment P ≤ 11 / 10)
    {scoreCap : URat} (hcap_v : scoreCap.valid = true) (hcap_nn : 0 ≤ scoreCap.toReal)
    {k : Nat} (hk : k ≤ 5) {b : Box5} {mode : LeafMode}
    (hp_box : (P (Ioi (0 : ℝ)) : ℝ) ∈ Icc b.pL.toReal b.pU.toReal)
    (hpU25 : b.pU.toReal ≤ 2 / 5)
    (hu_box : u ∈ Icc b.uL.toReal b.uU.toReal)
    (hku : 5 * (P (Ioi (0 : ℝ)) : ℝ) + signScaleH P * H = (k : ℝ) + u)
    {plI puI vlI vhI sI ulI uhI s0 s1 vInt h3HiD : DInterval}
    {a0lS a0S a1S o0S o1S dS dCapS rhoLoS bkLo cumBkHi cheapS incS incLeftS incLipS gaussLipS
     normLoS centHiS : SInt}
    (hplI : plI.mem b.pL.toReal) (hpuI : puI.mem b.pU.toReal)
    (hvl_nn : 0 ≤ vlI.lo.toReal)
    (hvl : vlI.lo.toReal ≤ (P (Ioi (0 : ℝ)) : ℝ) * (1 - (P (Ioi (0 : ℝ)) : ℝ)))
    (hvh : (P (Ioi (0 : ℝ)) : ℝ) * (1 - (P (Ioi (0 : ℝ)) : ℝ)) ≤ vhI.hi.toReal)
    (hvh_q : vhI.hi.toReal ≤ 1 / 4)
    (hs_nn : 0 ≤ sI.lo.toReal) (hsI : sI.mem (Mixture.signNoiseBudget P))
    (hulI : ulI.mem b.uL.toReal) (huhI : uhI.mem b.uU.toReal)
    (hs0_nn : 0 ≤ s0.lo.toReal) (hs0_m : s0.mem (∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P))
    (hs1_nn : 0 ≤ s1.lo.toReal) (hs1_m : s1.mem (∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P))
    (ho0_pos : 0 < o0S.toReal) (ho1_pos : 0 < o1S.toReal)
    (ha0_nn : 0 ≤ a0) (ha1_nn : 0 ≤ a1)
    (ha0_in : a0 ∈ Icc a0lS.toReal a0S.toReal) (ha1_le : a1 ≤ a1S.toReal)
    (ha_sum : a0 + a1 ≤ dS.toReal)
    (hbdd0 : ∀ᵐ x ∂Mixture.negativeSignNoise P, -o0S.toReal ≤ x ∧ x ≤ a0)
    (hbdd1 : ∀ᵐ x ∂Mixture.positiveSignNoise P, -a1 ≤ x ∧ x ≤ o1S.toReal)
    (hdDef_le : supportGapDefect P ≤ dCapS.toReal)
    (hh3_pg : (⟨h3HiD.hi, h3HiD.hi⟩ : DInterval).posGuard = true)
    (hh3_hi : (signScaleH P) ^ 3 ≤ h3HiD.hi.toReal)
    (hrho_lo : rhoLoS.toReal ≤ thirdAbsoluteMoment P)
    (hhp : ∀ {σ : ℝ}, σ ≤ Real.sqrt 10 →
      bernoulliDefectSq σ (P (Ioi (0 : ℝ)) : ℝ) +
        6 * ((P (Ioi (0 : ℝ)) : ℝ) * (1 - (P (Ioi (0 : ℝ)) : ℝ))) * inwardConcaveF a0 a1 +
        (1 - (P (Ioi (0 : ℝ)) : ℝ)) * (∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P) *
          (3 * (P (Ioi (0 : ℝ)) : ℝ) * (σ + 3) - 6 * a0) +
        (P (Ioi (0 : ℝ)) : ℝ) * (∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P) *
          (3 * (1 - (P (Ioi (0 : ℝ)) : ℝ)) * (σ + 1) - 6 * a1) -
        (σ + 1) * (1 - (P (Ioi (0 : ℝ)) : ℝ)) * (∫ x : ℝ, x ^ 3 ∂Mixture.negativeSignNoise P) +
        (σ - 1) * (P (Ioi (0 : ℝ)) : ℝ) * (∫ x : ℝ, x ^ 3 ∂Mixture.positiveSignNoise P) ≤
      supportGapDefect P * (signScaleH P) ^ 3)
    (hvInt_m : vInt.mem (Mixture.signCountVariance P 5 k))
    (hbk_nn : 0 ≤ bkLo.toReal) (hbk_le : bkLo.toReal ≤ signBinomWeight 5 (P (Ioi (0 : ℝ)) : ℝ) k)
    (hcheap_b : 1 - cheapS.toReal ≤
      (Mixture.pairedNoiseLaw (Mixture.negativeSignNoise P) (Mixture.positiveSignNoise P) 5).real
        {ω | u < commonNoiseSum 5 k (fun i => (ω i).1) (fun i => (ω i).2)})
    (hcum_b : (∑ j ∈ Finset.range (k + 1), signBinomWeight 5 (P (Ioi (0 : ℝ)) : ℝ) j) ≤ cumBkHi.toReal)
    (hnorm_b : normLoS.toReal ≤ gaussianCDF (((k : ℝ) + b.uL.toReal - 5 * (P (Ioi (0 : ℝ)) : ℝ)) /
      (Real.sqrt 5 * signScaleH P)))
    (hcent_b : (∑ j ∈ Finset.range (k + 1), signBinomWeight 5 (P (Ioi (0 : ℝ)) : ℝ) j) -
      gaussianCDF (((k : ℝ) + b.uL.toReal - 5 * (P (Ioi (0 : ℝ)) : ℝ)) /
        (Real.sqrt 5 * signScaleH P)) ≤ centHiS.toReal)
    (hinc_tot : (∑ j ∈ Finset.Ico (k + 1) 6,
      signBinomWeight 5 (P (Ioi (0 : ℝ)) : ℝ) j *
        (Mixture.pairedNoiseLaw (Mixture.negativeSignNoise P) (Mixture.positiveSignNoise P) 5).real
          {ω | commonNoiseSum 5 j (fun i => (ω i).1) (fun i => (ω i).2) ≤
            u - ((j : ℝ) - (k : ℝ))}) -
      gaussianCDF (((k : ℝ) + u - 5 * (P (Ioi (0 : ℝ)) : ℝ)) / (Real.sqrt 5 * signScaleH P)) ≤
      incS.toReal -
        gaussianCDF (((k : ℝ) + b.uL.toReal - 5 * (P (Ioi (0 : ℝ)) : ℝ)) /
          (Real.sqrt 5 * signScaleH P)))
    (hinc_aff : (∑ j ∈ Finset.Ico (k + 1) 6,
      signBinomWeight 5 (P (Ioi (0 : ℝ)) : ℝ) j *
        (Mixture.pairedNoiseLaw (Mixture.negativeSignNoise P) (Mixture.positiveSignNoise P) 5).real
          {ω | commonNoiseSum 5 j (fun i => (ω i).1) (fun i => (ω i).2) ≤
            u - ((j : ℝ) - (k : ℝ))}) -
      gaussianCDF (((k : ℝ) + u - 5 * (P (Ioi (0 : ℝ)) : ℝ)) / (Real.sqrt 5 * signScaleH P)) ≤
      incLeftS.toReal -
        gaussianCDF (((k : ℝ) + b.uL.toReal - 5 * (P (Ioi (0 : ℝ)) : ℝ)) /
          (Real.sqrt 5 * signScaleH P)) +
        (incLipS.toReal - gaussLipS.toReal) * (u - b.uL.toReal))
    (hleaf : checkLeafStage4ModeDI scoreCap k mode plI puI ⟨vlI.lo, vlI.lo⟩ ⟨vhI.hi, vhI.hi⟩
      sI ulI uhI s0 s1 vInt ⟨o0S, o0S⟩ ⟨o1S, o1S⟩ a0lS a0S a1S o0S o1S dS dCapS h3HiD.hi rhoLoS
      bkLo cumBkHi cheapS incS incLeftS incLipS gaussLipS normLoS centHiS = true) :
    Real.sqrt 5 / thirdAbsoluteMoment P *
      (rawSumCDF P 5 H - gaussianCDF (H / Real.sqrt 5)) ≤ scoreCap.toReal := by
  unfold checkLeafStage4ModeDI at hleaf
  dsimp only at hleaf
  set one := DInterval.ofNat 1
  set rhoLoPt : DInterval := ⟨rhoLoS, rhoLoS⟩
  cases hrho_pg : rhoLoPt.posGuard with
  | false => rw [hrho_pg] at hleaf; simp at hleaf
  | true =>
    simp only [hrho_pg, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hleaf
    have hrho_pos : 0 < rhoLoS.toReal := (DInterval.posGuard_iff rhoLoPt).mp hrho_pg
    set multHiS := (DInterval.divPos ⟨sqrt5DI.hi, sqrt5DI.hi⟩ rhoLoPt).hi
    set capDI := DInterval.ofURat scoreCap
    set a0Pt : DInterval := ⟨a0S, a0S⟩
    set a1Pt : DInterval := ⟨a1S, a1S⟩
    set h3HiPt : DInterval := ⟨h3HiD.hi, h3HiD.hi⟩
    set vlLo : DInterval := ⟨vlI.lo, vlI.lo⟩
    set vhHi : DInterval := ⟨vhI.hi, vhI.hi⟩
    set o0 : DInterval := ⟨o0S, o0S⟩
    set o1 : DInterval := ⟨o1S, o1S⟩
    have hcapDI := DInterval.mem_ofURat hcap_v
    have hmult_ge : Real.sqrt 5 / thirdAbsoluteMoment P ≤ multHiS.toReal := by
      have hm := DInterval.mem_divPos hrho_pg (pt_mem sqrt5DI.hi) (pt_mem rhoLoS)
      have h1 : Real.sqrt 5 / thirdAbsoluteMoment P ≤ sqrt5DI.hi.toReal / rhoLoS.toReal :=
        (div_le_div_of_nonneg_right mem_sqrt5DI.2 hP.thirdAbsoluteMoment_pos.le).trans
          (div_le_div_of_nonneg_left ((Real.sqrt_nonneg 5).trans mem_sqrt5DI.2) hrho_pos hrho_lo)
      exact h1.trans hm.2
    have hscore_pos_mult : 0 < Real.sqrt 5 / thirdAbsoluteMoment P :=
      div_pos (Real.sqrt_pos.mpr (by norm_num)) hP.thirdAbsoluteMoment_pos
    cases mode with
    | emptyMean => simp at hleaf
    | emptyPhase => simp at hleaf
    | emptyRho => simp at hleaf
    | fast =>
      dsimp only at hleaf
      set ownLossLo := (DInterval.mul ⟨bkLo, bkLo⟩ ⟨SInt.sub one.lo cheapS, SInt.sub one.lo cheapS⟩).lo
      set d1 := SInt.sub (SInt.add (SInt.sub cumBkHi ownLossLo) incS) normLoS
      set d2 := SInt.add (SInt.sub centHiS ownLossLo) incS
      set diffFast := SInt.maxZero (SInt.min d1 d2)
      have hown_le : ownLossLo.toReal ≤
          signBinomWeight 5 (P (Ioi (0 : ℝ)) : ℝ) k *
            (Mixture.pairedNoiseLaw (Mixture.negativeSignNoise P)
              (Mixture.positiveSignNoise P) 5).real
              {ω | u < commonNoiseSum 5 k (fun i => (ω i).1) (fun i => (ω i).2)} := by
        have hm := DInterval.mem_mul (pt_mem bkLo) (pt_mem (SInt.sub one.lo cheapS))
        rw [SInt.toReal_sub, DInterval.toReal_ofNat_lo, Nat.cast_one] at hm
        rcases le_or_gt 0 (1 - cheapS.toReal) with hc_nn | hc_neg
        · exact hm.1.trans (mul_le_mul hbk_le hcheap_b hc_nn (hbk_nn.trans hbk_le))
        · exact hm.1.trans ((mul_nonpos_of_nonneg_of_nonpos hbk_nn hc_neg.le).trans
            (mul_nonneg (hbk_nn.trans hbk_le) measureReal_nonneg))
      have hraw_count := rawSumCDF_le_signCount_outgoing_incoming hP hk hku
      change rawSumCDF P 5 H ≤
        (∑ j ∈ Finset.range (k + 1), signBinomWeight 5 (P (Ioi (0 : ℝ)) : ℝ) j) -
        signBinomWeight 5 (P (Ioi (0 : ℝ)) : ℝ) k *
          (Mixture.pairedNoiseLaw (Mixture.negativeSignNoise P) (Mixture.positiveSignNoise P) 5).real
            {ω | u < commonNoiseSum 5 k (fun i => (ω i).1) (fun i => (ω i).2)} +
        ∑ j ∈ Finset.Ico (k + 1) 6,
          signBinomWeight 5 (P (Ioi (0 : ℝ)) : ℝ) j *
            (Mixture.pairedNoiseLaw (Mixture.negativeSignNoise P) (Mixture.positiveSignNoise P) 5).real
              {ω | commonNoiseSum 5 j (fun i => (ω i).1) (fun i => (ω i).2) ≤
                u - ((j : ℝ) - (k : ℝ))} at hraw_count
      have hH_sr : H / Real.sqrt 5 =
          ((k : ℝ) + u - 5 * (P (Ioi (0 : ℝ)) : ℝ)) / (Real.sqrt 5 * signScaleH P) := by
        field_simp [(signScaleH_pos hP).ne', (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 5)).ne']
        linarith [hku]
      have hdiff_le : rawSumCDF P 5 H - gaussianCDF (H / Real.sqrt 5) ≤ diffFast.toReal := by
        rw [hH_sr]
        dsimp [diffFast, d1, d2]
        simp only [SInt.toReal_maxZero, SInt.toReal_min, SInt.toReal_sub, SInt.toReal_add]
        refine le_trans ?_ (le_max_right 0 _)
        exact le_min
          (by linarith [hraw_count, hcum_b, hown_le, hinc_tot, hnorm_b])
          (by linarith [hraw_count, hcent_b, hown_le, hinc_tot])
      have hble := (SInt.ble_iff_toReal_le _ _).mp hleaf
      have hm := DInterval.mem_mul (pt_mem multHiS) (pt_mem diffFast)
      rcases le_or_gt (rawSumCDF P 5 H - gaussianCDF (H / Real.sqrt 5)) 0 with hd_np | hd_pos
      · exact (mul_nonpos_of_nonneg_of_nonpos hscore_pos_mult.le hd_np).trans hcap_nn
      · exact (mul_le_mul hmult_ge hdiff_le hd_pos.le
          (hscore_pos_mult.le.trans hmult_ge)).trans (hm.2.trans (hble.trans hcapDI.1))
    | coupled aa20 dw =>
      dsimp only at hleaf
      by_cases haa_g : (Nat.ble 1 aa20 && quarticKDI.posGuard) = true
      · simp only [haa_g, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hleaf
        simp only [Bool.and_eq_true] at haa_g
        set aa := DInterval.ofURat ⟨aa20, 20⟩
        set denomQ := DInterval.mul quarticKDI (DInterval.pow aa 4)
        cases hdQ_pg : denomQ.posGuard with
        | false => rw [hdQ_pg] at hleaf; simp at hleaf
        | true =>
          simp only [hdQ_pg, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hleaf
          cases hxl : boundedCubicLoDI s0 o0S with
          | none => rw [hxl] at hleaf; simp at hleaf
          | some xlS =>
            rw [hxl] at hleaf
            cases hxh : cubicUpperHiDI s0 a0S with
            | none => rw [hxh] at hleaf; simp at hleaf
            | some xhS =>
              rw [hxh] at hleaf
              cases hyl : boundedCubicLoDI s1 a1S with
              | none => rw [hyl] at hleaf; simp at hleaf
              | some ylS =>
                rw [hyl] at hleaf
                cases hyh : cubicUpperHiDI s1 o1S with
                | none => rw [hyh] at hleaf; simp at hleaf
                | some yhS =>
                  rw [hyh] at hleaf
                  cases hc0u : cubicUpperHiDI s0 o0S with
                  | none => rw [hc0u] at hleaf; simp at hleaf
                  | some c0uS =>
                    rw [hc0u] at hleaf
                    cases hh3L : DInterval.sqrtChecked
                        (DInterval.pow (DInterval.add vlLo ⟨sI.lo, sI.lo⟩) 3) with
                    | none => rw [hh3L] at hleaf; simp at hleaf
                    | some h3LoD =>
                      rw [hh3L] at hleaf; dsimp only at hleaf
                      by_cases hxy_g : (SInt.ble xlS xhS && SInt.ble ylS yhS &&
                          (⟨h3LoD.lo, h3LoD.lo⟩ : DInterval).posGuard) = true
                      · simp only [hxy_g, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hleaf
                        simp only [Bool.and_eq_true] at hxy_g
                        rcases hplB : buildLeafPlanesDI plI puI vlLo vhHi s0 s1 o0 o1
                            h3HiPt rhoLoPt ⟨h3LoD.lo, h3LoD.lo⟩ a0lS a0S a1S dS dCapS
                            xlS xhS ylS yhS c0uS yhS with ⟨planes, _⟩
                        rw [hplB] at hleaf; dsimp only at hleaf
                        set baseB := buildLeafQuarticBaseBDI k ulI uhI s0 s1 vInt aa denomQ
                          o0 o1 a0Pt a1Pt bkLo cumBkHi normLoS centHiS incLeftS incLipS gaussLipS
                        obtain ⟨hm0_m, hm1_m, _, _, _, hplanes_v⟩ :=
                          leaf_planes_sound hP hρ_hi hp_box hpU25 hplI hpuI
                            hvl_nn hvl hvh hvh_q hs_nn hsI hs0_nn hs0_m hs1_nn hs1_m
                            ho0_pos ho1_pos ha0_nn ha1_nn ha0_in ha1_le ha_sum
                            hbdd0 hbdd1 hdDef_le hh3_hi hrho_lo hrho_pos hhp
                            hxl hxh hyl hyh hc0u hyh hh3L hxy_g.2 hplB
                        have hbdd0S : ∀ᵐ x ∂Mixture.negativeSignNoise P,
                            -o0S.toReal ≤ x ∧ x ≤ a0S.toReal := by
                          filter_upwards [hbdd0] with x hx; exact ⟨hx.1, hx.2.trans ha0_in.2⟩
                        have hbdd1S : ∀ᵐ x ∂Mixture.positiveSignNoise P,
                            -a1S.toReal ≤ x ∧ x ≤ o1S.toReal := by
                          filter_upwards [hbdd1] with x hx; exact ⟨by linarith [hx.1, ha1_le], hx.2⟩
                        obtain ⟨bReal, t, ht_mem, hb_le, hcxy_m, hbern_le⟩ :=
                          leaf_quartic_bernstein_bound hP hk (Nat.le_of_ble_eq_true haa_g.1) hku
                            hbk_nn hbk_le hcum_b hnorm_b hcent_b hinc_aff
                            hulI huhI hu_box hs0_m hs1_m hvInt_m
                            ho0_pos.le ho1_pos.le (ha0_nn.trans ha0_in.2) (ha1_nn.trans ha1_le)
                            hbdd0S hbdd1S hdQ_pg
                        have hstep_le : ∀ i : Fin 5,
                            bReal i +
                              (((5 - k : ℕ) : ℝ) * bkLo.toReal *
                                (a0S.toReal - o0S.toReal -
                                  4 * (b.uL.toReal + (i.val : ℝ) / 4 *
                                    (b.uU.toReal - b.uL.toReal))) /
                                (outgoingQuarticK * (⟨aa20, 20⟩ : URat).toReal ^ 4)) *
                                (∫ x : ℝ, x ^ 3 ∂Mixture.negativeSignNoise P) +
                              ((k : ℝ) * bkLo.toReal *
                                (o1S.toReal - a1S.toReal -
                                  4 * (b.uL.toReal + (i.val : ℝ) / 4 *
                                    (b.uU.toReal - b.uL.toReal))) /
                                (outgoingQuarticK * (⟨aa20, 20⟩ : URat).toReal ^ 4)) *
                                (∫ x : ℝ, x ^ 3 ∂Mixture.positiveSignNoise P) ≤
                            (evalCoupledBernstein5Hi k ⟨xlS, xhS⟩ ⟨ylS, yhS⟩
                              planes baseB ulI uhI ⟨bkLo, bkLo⟩ a0Pt o0 a1Pt o1 denomQ dw).toReal := by
                          intro i
                          obtain ⟨hcxi, hcyi⟩ := hcxy_m i
                          have hdual := evalDualLinearHiDI_sound hm0_m hm1_m hplanes_v hcxi hcyi
                            (bS := baseB.get i.val) (ws := dw.get i.val)
                          have hbi := hb_le i
                          unfold evalCoupledBernstein5Hi
                          dsimp only
                          simp only [SInt.toReal_max]
                          fin_cases i
                          · exact (by linarith [hbi, hdual] : _ ≤ _).trans
                              ((le_max_left _ _).trans ((le_max_left _ _).trans
                                ((le_max_left _ _).trans (le_max_left _ _))))
                          · exact (by linarith [hbi, hdual] : _ ≤ _).trans
                              ((le_max_right _ _).trans ((le_max_left _ _).trans
                                ((le_max_left _ _).trans (le_max_left _ _))))
                          · exact (by linarith [hbi, hdual] : _ ≤ _).trans
                              ((le_max_right _ _).trans
                                ((le_max_left _ _).trans (le_max_left _ _)))
                          · exact (by linarith [hbi, hdual] : _ ≤ _).trans
                              ((le_max_right _ _).trans (le_max_left _ _))
                          · exact (by linarith [hbi, hdual] : _ ≤ _).trans
                              (le_max_right _ _)
                        have hdiff_mc := hbern_le.trans
                          (bernsteinExpansion4_le_of_forall_le hstep_le ht_mem)
                        have hble := (SInt.ble_iff_toReal_le _ _).mp hleaf
                        rcases le_or_gt (rawSumCDF P 5 H - gaussianCDF (H / Real.sqrt 5)) 0
                            with hd_np | hd_pos
                        · exact (mul_nonpos_of_nonneg_of_nonpos hscore_pos_mult.le hd_np).trans hcap_nn
                        · set mc := evalCoupledBernstein5Hi k ⟨xlS, xhS⟩ ⟨ylS, yhS⟩
                            planes baseB ulI uhI ⟨bkLo, bkLo⟩ a0Pt o0 a1Pt o1 denomQ dw
                          have hmp_ge : rawSumCDF P 5 H - gaussianCDF (H / Real.sqrt 5) ≤
                              (SInt.maxZero mc).toReal := by
                            rw [SInt.toReal_maxZero]
                            exact hdiff_mc.trans (le_max_right 0 _)
                          have hm := DInterval.mem_mul (pt_mem multHiS) (pt_mem (SInt.maxZero mc))
                          exact (mul_le_mul hmult_ge hmp_ge hd_pos.le
                            (hscore_pos_mult.le.trans hmult_ge)).trans (hm.2.trans (hble.trans hcapDI.1))
                      · simp [hxy_g] at hleaf
      · simp [haa_g] at hleaf
    | normalized aa20 p1 p2 =>
      dsimp only at hleaf
      by_cases haa_g : (Nat.ble 1 aa20 && quarticKDI.posGuard) = true
      · simp only [haa_g, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hleaf
        simp only [Bool.and_eq_true] at haa_g
        set aa := DInterval.ofURat ⟨aa20, 20⟩
        set denomQ := DInterval.mul quarticKDI (DInterval.pow aa 4)
        cases hdQ_pg : denomQ.posGuard with
        | false => rw [hdQ_pg] at hleaf; simp at hleaf
        | true =>
          simp only [hdQ_pg, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hleaf
          cases hxl : boundedCubicLoDI s0 o0S with
          | none => rw [hxl] at hleaf; simp at hleaf
          | some xlS =>
            rw [hxl] at hleaf
            cases hxh : cubicUpperHiDI s0 a0S with
            | none => rw [hxh] at hleaf; simp at hleaf
            | some xhS =>
              rw [hxh] at hleaf
              cases hyl : boundedCubicLoDI s1 a1S with
              | none => rw [hyl] at hleaf; simp at hleaf
              | some ylS =>
                rw [hyl] at hleaf
                cases hyh : cubicUpperHiDI s1 o1S with
                | none => rw [hyh] at hleaf; simp at hleaf
                | some yhS =>
                  rw [hyh] at hleaf
                  cases hc0u : cubicUpperHiDI s0 o0S with
                  | none => rw [hc0u] at hleaf; simp at hleaf
                  | some c0uS =>
                    rw [hc0u] at hleaf
                    cases hh3L : DInterval.sqrtChecked
                        (DInterval.pow (DInterval.add vlLo ⟨sI.lo, sI.lo⟩) 3) with
                    | none => rw [hh3L] at hleaf; simp at hleaf
                    | some h3LoD =>
                      rw [hh3L] at hleaf; dsimp only at hleaf
                      by_cases hxy_g : (SInt.ble xlS xhS && SInt.ble ylS yhS &&
                          (⟨h3LoD.lo, h3LoD.lo⟩ : DInterval).posGuard) = true
                      · simp only [hxy_g, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hleaf
                        simp only [Bool.and_eq_true] at hxy_g
                        rcases hplB : buildLeafPlanesDI plI puI vlLo vhHi s0 s1 o0 o1
                            h3HiPt rhoLoPt ⟨h3LoD.lo, h3LoD.lo⟩ a0lS a0S a1S dS dCapS
                            xlS xhS ylS yhS c0uS yhS with ⟨planes, offsetLoS⟩
                        rw [hplB] at hleaf; dsimp only at hleaf
                        simp only [Bool.and_eq_true] at hleaf
                        rcases hleaf with ⟨hok1, hok2⟩
                        set baseB := buildLeafQuarticBaseBDI k ulI uhI s0 s1 vInt aa denomQ
                          o0 o1 a0Pt a1Pt bkLo cumBkHi normLoS centHiS incLeftS incLipS gaussLipS
                        obtain ⟨hm0_m, hm1_m, hcxRho_m, hcyRho_m, hoffset_le, hplanes_v⟩ :=
                          leaf_planes_sound hP hρ_hi hp_box hpU25 hplI hpuI
                            hvl_nn hvl hvh hvh_q hs_nn hsI hs0_nn hs0_m hs1_nn hs1_m
                            ho0_pos ho1_pos ha0_nn ha1_nn ha0_in ha1_le ha_sum
                            hbdd0 hbdd1 hdDef_le hh3_hi hrho_lo hrho_pos hhp
                            hxl hxh hyl hyh hc0u hyh hh3L hxy_g.2 hplB
                        have hbdd0S : ∀ᵐ x ∂Mixture.negativeSignNoise P,
                            -o0S.toReal ≤ x ∧ x ≤ a0S.toReal := by
                          filter_upwards [hbdd0] with x hx; exact ⟨hx.1, hx.2.trans ha0_in.2⟩
                        have hbdd1S : ∀ᵐ x ∂Mixture.positiveSignNoise P,
                            -a1S.toReal ≤ x ∧ x ≤ o1S.toReal := by
                          filter_upwards [hbdd1] with x hx; exact ⟨by linarith [hx.1, ha1_le], hx.2⟩
                        obtain ⟨bReal, t, ht_mem, hb_le, hcxy_m, hbern_le⟩ :=
                          leaf_quartic_bernstein_bound hP hk (Nat.le_of_ble_eq_true haa_g.1) hku
                            hbk_nn hbk_le hcum_b hnorm_b hcent_b hinc_aff
                            hulI huhI hu_box hs0_m hs1_m hvInt_m
                            ho0_pos.le ho1_pos.le (ha0_nn.trans ha0_in.2) (ha1_nn.trans ha1_le)
                            hbdd0S hbdd1S hdQ_pg
                        set pm := (b.pL.toReal + b.pU.toReal) / 2
                        set m0 := ∫ x : ℝ, x ^ 3 ∂Mixture.negativeSignNoise P
                        set m1 := ∫ x : ℝ, x ^ 3 ∂Mixture.positiveSignNoise P
                        set L_rho := -(1 - pm) * m0 + pm * m1
                        set pmI := DInterval.divNat (DInterval.add plI puI) 2
                        set swI := DInterval.sub (DInterval.mul h3HiPt rhoLoPt) ⟨offsetLoS, offsetLoS⟩
                        have hsw_m : swI.mem (h3HiD.hi.toReal * rhoLoS.toReal - offsetLoS.toReal) :=
                          DInterval.mem_sub
                            (DInterval.mem_mul (pt_mem h3HiD.hi) (pt_mem rhoLoS))
                            (pt_mem offsetLoS)
                        have hsq5_hi_nn : 0 ≤ sqrt5DI.hi.toReal :=
                          (Real.sqrt_nonneg 5).trans mem_sqrt5DI.2
                        rcases le_or_gt (rawSumCDF P 5 H - gaussianCDF (H / Real.sqrt 5)) 0
                            with hd_np | hd_pos
                        · exact (mul_nonpos_of_nonneg_of_nonpos hscore_pos_mult.le hd_np).trans hcap_nn
                        · rcases le_total L_rho (h3HiD.hi.toReal * rhoLoS.toReal - offsetLoS.toReal)
                              with hpiece1 | hpiece2
                          · have hp1_valid : PlaneListValid m0 m1
                                (planes ++ [(DInterval.neg (DInterval.sub one pmI), pmI,
                                  ⟨swI.hi, swI.hi⟩)]) := by
                              refine PlaneListValid.append hplanes_v ?_
                              intro pl hpl
                              rcases List.mem_singleton.mp hpl with rfl
                              exact ⟨-(1 - pm), pm, swI.hi.toReal, hcxRho_m, hcyRho_m,
                                pt_mem swI.hi, by dsimp [L_rho] at hpiece1; linarith [hsw_m.2]⟩
                            cases p1 with
                            | empty ws =>
                              exact False.elim (checkDualEmptyDI_sound hm0_m hm1_m hp1_valid hok1)
                            | active dw =>
                              have hall := checkNormPiece5_sound_false hok1 hm0_m hm1_m hp1_valid
                                hsq5_hi_nn (pt_mem sqrt5DI.hi) hcapDI hb_le hcxy_m
                              have hsum_le := bernsteinExpansion4_le_of_forall_le
                                (fun i => le_of_sub_nonpos (hall i)) ht_mem
                              have hmul_sum : sqrt5DI.hi.toReal *
                                  (rawSumCDF P 5 H - gaussianCDF (H / Real.sqrt 5)) ≤
                                  scoreCap.toReal * rhoLoS.toReal := by
                                have := mul_le_mul_of_nonneg_left hbern_le hsq5_hi_nn
                                dsimp only at this
                                have h2 : ∀ (f : Fin 5 → ℝ),
                                    sqrt5DI.hi.toReal * (∑ i : Fin 5, f i * bernsteinBasis 4 i.val t) =
                                      ∑ i : Fin 5, (sqrt5DI.hi.toReal * f i) * bernsteinBasis 4 i.val t := by
                                  intro f; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
                                rw [h2] at this
                                linarith
                              rw [div_mul_eq_mul_div, div_le_iff₀ hP.thirdAbsoluteMoment_pos]
                              calc
                                Real.sqrt 5 * (rawSumCDF P 5 H - gaussianCDF (H / Real.sqrt 5))
                                  ≤ sqrt5DI.hi.toReal *
                                      (rawSumCDF P 5 H - gaussianCDF (H / Real.sqrt 5)) :=
                                    mul_le_mul_of_nonneg_right mem_sqrt5DI.2 hd_pos.le
                                _ ≤ scoreCap.toReal * rhoLoS.toReal := hmul_sum
                                _ ≤ scoreCap.toReal * thirdAbsoluteMoment P :=
                                    mul_le_mul_of_nonneg_left hrho_lo hcap_nn
                          · have hp2_valid : PlaneListValid m0 m1
                                (planes ++ [(DInterval.neg (DInterval.neg (DInterval.sub one pmI)),
                                  DInterval.neg pmI, ⟨SInt.negate swI.lo, SInt.negate swI.lo⟩)]) := by
                              refine PlaneListValid.append hplanes_v ?_
                              intro pl hpl
                              rcases List.mem_singleton.mp hpl with rfl
                              refine ⟨1 - pm, -pm, (SInt.negate swI.lo).toReal,
                                by simpa using DInterval.mem_neg hcxRho_m,
                                DInterval.mem_neg hcyRho_m, pt_mem (SInt.negate swI.lo), ?_⟩
                              rw [SInt.toReal_negate]; dsimp [L_rho] at hpiece2; linarith [hsw_m.1]
                            cases p2 with
                            | empty ws =>
                              exact False.elim (checkDualEmptyDI_sound hm0_m hm1_m hp2_valid hok2)
                            | active dw =>
                              set invH3 := DInterval.invPos h3HiPt
                              set c_r := capDI.lo.toReal * invH3.lo.toReal
                              have hcDen_m : (DInterval.mul ⟨capDI.lo, capDI.lo⟩
                                  ⟨invH3.lo, invH3.lo⟩).mem c_r :=
                                DInterval.mem_mul (pt_mem capDI.lo) (pt_mem invH3.lo)
                              have hall := checkNormPiece5_sound_true hok2 hm0_m hm1_m hp2_valid
                                hsq5_hi_nn (pt_mem sqrt5DI.hi) hcDen_m hcxRho_m hcyRho_m hb_le hcxy_m
                              have hsum_le := bernsteinExpansion4_le_of_forall_le
                                (fun i => le_of_sub_nonpos (hall i)) ht_mem
                              have hmul_sum : sqrt5DI.hi.toReal *
                                  (rawSumCDF P 5 H - gaussianCDF (H / Real.sqrt 5)) ≤
                                  c_r * (offsetLoS.toReal + L_rho) := by
                                have := mul_le_mul_of_nonneg_left hbern_le hsq5_hi_nn
                                dsimp only at this
                                have h2 : ∀ (f : Fin 5 → ℝ),
                                    sqrt5DI.hi.toReal * (∑ i : Fin 5, f i * bernsteinBasis 4 i.val t) =
                                      ∑ i : Fin 5, (sqrt5DI.hi.toReal * f i) * bernsteinBasis 4 i.val t := by
                                  intro f; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
                                rw [h2] at this
                                dsimp [L_rho]; linarith
                              have hh3Hi_pos : 0 < h3HiD.hi.toReal :=
                                (DInterval.posGuard_iff h3HiPt).mp hh3_pg
                              have hinv_m := DInterval.mem_invPos hh3_pg (pt_mem h3HiD.hi)
                              have hc_le : c_r ≤ scoreCap.toReal * (1 / h3HiD.hi.toReal) :=
                                mul_le_mul hcapDI.1 hinv_m.1 (nonnegDI_invPos h3HiPt).lo_nonneg hcap_nn
                              have hden_nn : 0 ≤ offsetLoS.toReal + L_rho := by
                                have : 0 < h3HiD.hi.toReal * rhoLoS.toReal := mul_pos hh3Hi_pos hrho_pos
                                linarith [hpiece2]
                              have hden_le : offsetLoS.toReal + L_rho ≤
                                  thirdAbsoluteMoment P * h3HiD.hi.toReal :=
                                hoffset_le.trans (mul_le_mul_of_nonneg_left hh3_hi
                                  hP.thirdAbsoluteMoment_pos.le)
                              have hc_prod : c_r * (offsetLoS.toReal + L_rho) ≤
                                  scoreCap.toReal * thirdAbsoluteMoment P := by
                                calc
                                  c_r * (offsetLoS.toReal + L_rho)
                                    ≤ (scoreCap.toReal * (1 / h3HiD.hi.toReal)) *
                                        (thirdAbsoluteMoment P * h3HiD.hi.toReal) :=
                                      mul_le_mul hc_le hden_le hden_nn (mul_nonneg hcap_nn (by positivity))
                                  _ = scoreCap.toReal * thirdAbsoluteMoment P := by
                                      field_simp [hh3Hi_pos.ne']
                              rw [div_mul_eq_mul_div, div_le_iff₀ hP.thirdAbsoluteMoment_pos]
                              calc
                                Real.sqrt 5 * (rawSumCDF P 5 H - gaussianCDF (H / Real.sqrt 5))
                                  ≤ sqrt5DI.hi.toReal *
                                      (rawSumCDF P 5 H - gaussianCDF (H / Real.sqrt 5)) :=
                                    mul_le_mul_of_nonneg_right mem_sqrt5DI.2 hd_pos.le
                                _ ≤ c_r * (offsetLoS.toReal + L_rho) := hmul_sum
                                _ ≤ scoreCap.toReal * thirdAbsoluteMoment P := hc_prod
                      · simp [hxy_g] at hleaf
      · simp [haa_g] at hleaf

attribute [local irreducible] checkLeafStage4ModeDI

theorem checkLeafStage4DI_sound {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {H α u a0 a1 : ℝ}
    (hρ_hi : thirdAbsoluteMoment P ≤ 11 / 10)
    {scoreCap : URat} (hcap_v : scoreCap.valid = true) (hcap_nn : 0 ≤ scoreCap.toReal)
    {k : Nat} (hk : k ≤ 5) {b : Box5} {hiU : URat} {mode : LeafMode}
    (hpLp : b.pL.pos = true) (hpLv : b.pL.valid = true) (hpUv : b.pU.valid = true)
    (hpLU : b.pL.toReal ≤ b.pU.toReal) (hpU25 : b.pU.toReal ≤ 2 / 5)
    (hlamLv : b.lamL.valid = true) (hhiUv : hiU.valid = true)
    (hal0 : 0 ≤ b.alL.toReal) (halU1 : b.alU.toReal ≤ 1)
    (hp_box : (P (Ioi (0 : ℝ)) : ℝ) ∈ Icc b.pL.toReal b.pU.toReal)
    (hlam_box : 5 * Mixture.signNoiseBudget P ∈ Icc b.lamL.toReal hiU.toReal)
    (hα_box : α ∈ Icc b.alL.toReal b.alU.toReal)
    (hu_box : u ∈ Icc b.uL.toReal b.uU.toReal)
    (hα0 : (1 - (P (Ioi (0 : ℝ)) : ℝ)) * (∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P) =
      (1 - α) * Mixture.signNoiseBudget P)
    (hα1 : (P (Ioi (0 : ℝ)) : ℝ) * (∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P) =
      α * Mixture.signNoiseBudget P)
    (hku : 5 * (P (Ioi (0 : ℝ)) : ℝ) + signScaleH P * H = (k : ℝ) + u)
    {plI puI pI vlI vhI loI hiI lamI alI ahI alphaI ulI uhI sI s0 s1 h3HiD : DInterval}
    {a0lS a0S a1S o0S o1S dS dCapS rhoLoS : SInt}
    (hplI : plI.mem b.pL.toReal) (hpuI : puI.mem b.pU.toReal)
    (hpI_all : ∀ x ∈ Icc b.pL.toReal b.pU.toReal, pI.mem x)
    (hvl_nn : 0 ≤ vlI.lo.toReal)
    (hvlI : vlI.mem (b.pL.toReal * (1 - b.pL.toReal)))
    (hvhI : vhI.mem (b.pU.toReal * (1 - b.pU.toReal)))
    (hv_ord : b.pL.toReal * (1 - b.pL.toReal) ≤
          (P (Ioi (0 : ℝ)) : ℝ) * (1 - (P (Ioi (0 : ℝ)) : ℝ)) ∧
        (P (Ioi (0 : ℝ)) : ℝ) * (1 - (P (Ioi (0 : ℝ)) : ℝ)) ≤
          b.pU.toReal * (1 - b.pU.toReal))
    (hvh_q : vhI.hi.toReal ≤ 1 / 4)
    (hloI : loI.mem b.lamL.toReal) (hhiI : hiI.mem hiU.toReal)
    (hlamI : lamI.mem (5 * Mixture.signNoiseBudget P))
    (halI : alI.mem b.alL.toReal) (hahI : ahI.mem b.alU.toReal)
    (halphaI : alphaI.mem α)
    (hs_nn : 0 ≤ sI.lo.toReal) (hsI : sI.mem (Mixture.signNoiseBudget P))
    (hulI : ulI.mem b.uL.toReal) (huhI : uhI.mem b.uU.toReal)
    (hs0_nn : 0 ≤ s0.lo.toReal) (hs0_m : s0.mem (∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P))
    (hs1_nn : 0 ≤ s1.lo.toReal) (hs1_m : s1.mem (∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P))
    (ho0_pos : 0 < o0S.toReal) (ho1_pos : 0 < o1S.toReal)
    (ha0_nn : 0 ≤ a0) (ha1_nn : 0 ≤ a1)
    (ha0_in : a0 ∈ Icc a0lS.toReal a0S.toReal) (ha1_le : a1 ≤ a1S.toReal)
    (ha_sum : a0 + a1 ≤ dS.toReal)
    (hOut0 : ∀ᵐ x ∂Mixture.negativeSignNoise P, -o0S.toReal ≤ x)
    (hB0_in : ∀ᵐ x ∂Mixture.negativeSignNoise P, x ≤ a0)
    (hB1_in : ∀ᵐ x ∂Mixture.positiveSignNoise P, -a1 ≤ x)
    (hOut1 : ∀ᵐ x ∂Mixture.positiveSignNoise P, x ≤ o1S.toReal)
    (hdDef_le : supportGapDefect P ≤ dCapS.toReal)
    (hh3_pg : (⟨h3HiD.hi, h3HiD.hi⟩ : DInterval).posGuard = true)
    (hh3_hi : (signScaleH P) ^ 3 ≤ h3HiD.hi.toReal)
    (hrho_lo : rhoLoS.toReal ≤ thirdAbsoluteMoment P)
    (hhp : ∀ {σ : ℝ}, σ ≤ Real.sqrt 10 →
      bernoulliDefectSq σ (P (Ioi (0 : ℝ)) : ℝ) +
        6 * ((P (Ioi (0 : ℝ)) : ℝ) * (1 - (P (Ioi (0 : ℝ)) : ℝ))) * inwardConcaveF a0 a1 +
        (1 - (P (Ioi (0 : ℝ)) : ℝ)) * (∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P) *
          (3 * (P (Ioi (0 : ℝ)) : ℝ) * (σ + 3) - 6 * a0) +
        (P (Ioi (0 : ℝ)) : ℝ) * (∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P) *
          (3 * (1 - (P (Ioi (0 : ℝ)) : ℝ)) * (σ + 1) - 6 * a1) -
        (σ + 1) * (1 - (P (Ioi (0 : ℝ)) : ℝ)) * (∫ x : ℝ, x ^ 3 ∂Mixture.negativeSignNoise P) +
        (σ - 1) * (P (Ioi (0 : ℝ)) : ℝ) * (∫ x : ℝ, x ^ 3 ∂Mixture.positiveSignNoise P) ≤
      supportGapDefect P * (signScaleH P) ^ 3)
    (hleaf : checkLeafStage4DI scoreCap k b mode plI puI pI ⟨vlI.lo, vlI.lo⟩ ⟨vhI.hi, vhI.hi⟩
      loI hiI lamI alI ahI alphaI ulI uhI sI s0 s1 ⟨o0S, o0S⟩ ⟨o1S, o1S⟩
      a0lS a0S a1S o0S o1S dS dCapS h3HiD.hi rhoLoS = true) :
    Real.sqrt 5 / thirdAbsoluteMoment P *
      (rawSumCDF P 5 H - gaussianCDF (H / Real.sqrt 5)) ≤ scoreCap.toReal := by
  unfold checkLeafStage4DI at hleaf
  dsimp (config := { zetaDelta := false }) only at hleaf
  rcases hbm : binom5MassBoundsDI b.pL b.pU k with ⟨bkLo, _⟩
  rw [hbm] at hleaf; dsimp (config := { zetaDelta := false }) only at hleaf
  set one := DInterval.ofNat 1
  set a1Pt : DInterval := ⟨a1S, a1S⟩
  set vlLo : DInterval := ⟨vlI.lo, vlI.lo⟩
  set vhHi : DInterval := ⟨vhI.hi, vhI.hi⟩
  set o0 : DInterval := ⟨o0S, o0S⟩
  set cumBkHi := binom5CumHiAux plI (Nat.add k 1)
  set nVl := DInterval.mulNat 5 vlLo
  set nVh := DInterval.mulNat 5 vhHi
  set nV : DInterval := ⟨nVl.lo, nVh.hi⟩
  cases hnV_pg : nV.posGuard with
  | false => rw [hnV_pg] at hleaf; simp at hleaf
  | true =>
    simp only [hnV_pg, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hleaf
    set vRaw := DInterval.mul lamI
      (DInterval.add one
        (DInterval.divPos
          (DInterval.mul (DInterval.sub (DInterval.ofNat k) (DInterval.mulNat 5 pI))
            (DInterval.sub alphaI pI)) nV))
    set vSum := DInterval.add (DInterval.mulNat (Nat.sub 5 k) s0) (DInterval.mulNat k s1)
    set vIntLo := SInt.max (SInt.maxZero vRaw.lo) vSum.lo
    set vIntHi := SInt.min vRaw.hi vSum.hi
    by_cases hvInt_ord : (SInt.ble vIntLo vIntHi && SInt.ble SInt.zero vIntLo) = true
    · simp only [hvInt_ord, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hleaf
      simp only [Bool.and_eq_true] at hvInt_ord
      set vInt : DInterval := ⟨vIntLo, vIntHi⟩
      set cheapOpt : Option SInt :=
        if SInt.blt uhI.hi SInt.zero then
          let vMaxPt : DInterval := ⟨vIntHi, vIntHi⟩
          let denCh := DInterval.add vMaxPt (DInterval.sq ⟨uhI.hi, uhI.hi⟩)
          if denCh.posGuard then some (DInterval.divPos vMaxPt denCh).hi else none
        else some one.lo
      set numNorm := DInterval.sub (DInterval.add (DInterval.ofNat k) ulI) (DInterval.mulNat 5 puI)
      set denNormLo := (DInterval.add nVl loI).lo
      set denNormHi := (DInterval.add nVh hiI).hi
      by_cases hden_ord : SInt.ble denNormLo denNormHi = true
      · simp only [hden_ord, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hleaf
        set denNorm : DInterval :=
          if SInt.ble SInt.zero numNorm.lo then DInterval.add nVh hiI
          else if SInt.ble numNorm.hi SInt.zero then DInterval.add nVl loI
          else ⟨denNormLo, denNormHi⟩
        cases hcheap : cheapOpt with
        | none => rw [hcheap] at hleaf; simp at hleaf
        | some cheapS =>
          rw [hcheap] at hleaf
          cases hinc : incomingPerCount5DI k b.pL b.pU plI puI pI loI hiI lamI
              alI ahI alphaI ulI uhI s0 s1 o0 a1Pt nVl nVh with
          | none => rw [hinc] at hleaf; simp at hleaf
          | some incQuad =>
            rcases incQuad with ⟨incS, incLeftS, incLipS, gaussLipS⟩
            rw [hinc] at hleaf
            cases hnorm : normalLowerDI numNorm denNorm with
            | none => rw [hnorm] at hleaf; simp at hleaf
            | some normLoS =>
              rw [hnorm] at hleaf
              cases hcent : centeredBinomGauss5DI k b.pL b.pU plI puI pI loI hiI ulI nVl nVh with
              | none => rw [hcent] at hleaf; simp at hleaf
              | some centHiS =>
                rw [hcent] at hleaf; dsimp (config := { zetaDelta := false }) only at hleaf
                have hIn1_a1S : ∀ᵐ x ∂Mixture.positiveSignNoise P, -a1Pt.lo.toReal ≤ x := by
                  filter_upwards [hB1_in] with x hx; dsimp [a1Pt]; linarith [ha1_le]
                obtain ⟨hvInt_m, hcheap_b, hcum_b, hnorm_b, hcent_b, hinc_tot, hinc_aff⟩ :=
                  leaf_envelopes_sound (a1Pt := a1Pt) hP hk hpLp hpUv hpU25 hp_box
                    hplI hpuI hpI_all hvlI hvhI hlamLv hhiUv hlam_box
                    hloI hhiI hlamI halI hahI hal0 halU1 hα_box halphaI
                    hulI huhI hu_box hs0_m hs1_m hOut0 hIn1_a1S (pt_mem a1S)
                    hα0 hα1 hnV_pg hcheap hvInt_ord.2 hinc hnorm hcent
                have hbk_nn := binom5MassBoundsDI_lo_nonneg hpLv hpUv (hpLU.trans hpU25) hpU25 k
                have hbk_le := (binom5MassBoundsDI_sound hpLv hpUv (by linarith [hpU25]) hp_box hk).1
                rw [hbm] at hbk_nn hbk_le
                have hbdd0 : ∀ᵐ x ∂Mixture.negativeSignNoise P, -o0S.toReal ≤ x ∧ x ≤ a0 := by
                  filter_upwards [hOut0, hB0_in] with x h1 h2; exact ⟨h1, h2⟩
                have hbdd1 : ∀ᵐ x ∂Mixture.positiveSignNoise P, -a1 ≤ x ∧ x ≤ o1S.toReal := by
                  filter_upwards [hB1_in, hOut1] with x h1 h2; exact ⟨h1, h2⟩
                exact checkLeafStage4ModeDI_sound hP hρ_hi hcap_v hcap_nn hk hp_box hpU25 hu_box hku
                  hplI hpuI hvl_nn (hvlI.1.trans hv_ord.1) (hv_ord.2.trans hvhI.2) hvh_q hs_nn hsI
                  hulI huhI hs0_nn hs0_m hs1_nn hs1_m ho0_pos ho1_pos ha0_nn ha1_nn ha0_in ha1_le
                  ha_sum hbdd0 hbdd1 hdDef_le hh3_pg hh3_hi hrho_lo hhp hvInt_m hbk_nn hbk_le
                  hcheap_b hcum_b hnorm_b hcent_b hinc_tot hinc_aff hleaf
      · simp [hden_ord] at hleaf
    · simp [hvInt_ord] at hleaf

attribute [local irreducible] checkLeafStage4DI

private theorem checkLeafStage3DI_sound {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {H : ℝ} (hcons : Panel039ConservationPremise P H)
    (hsupp : ∀ᵐ x ∂(P : Measure ℝ), x ∈ Icc (-17 / 10 : ℝ) (11 / 5))
    (hm_hi : halfAbsMean P ≤ 61663 / 125000)
    (hγ_hi : thirdSignedMoment P ≤ 523583 / 1000000)
    (hρ_hi : thirdAbsoluteMoment P ≤ 11 / 10)
    {scoreCap : URat} (hcap_v : scoreCap.valid = true) (hcap_nn : 0 ≤ scoreCap.toReal)
    {k : Nat} (hk : k ≤ 5) {b : Box5} {hiU : URat} {cert : LeafCert} {α u : ℝ}
    (hpLp : b.pL.pos = true) (hpLv : b.pL.valid = true) (hpUv : b.pU.valid = true)
    (hpLU : b.pL.toReal ≤ b.pU.toReal) (hpU25 : b.pU.toReal ≤ 2 / 5)
    (hlamLv : b.lamL.valid = true) (hhiUv : hiU.valid = true)
    (hal0 : 0 ≤ b.alL.toReal) (halU1 : b.alU.toReal ≤ 1)
    (ha0Lv : b.a0L.valid = true) (ha0Uv : b.a0U.valid = true)
    (hp_box : (P (Ioi (0 : ℝ)) : ℝ) ∈ Icc b.pL.toReal b.pU.toReal)
    (hlam_box : 5 * Mixture.signNoiseBudget P ∈ Icc b.lamL.toReal hiU.toReal)
    (hα_box : α ∈ Icc b.alL.toReal b.alU.toReal)
    (hu_box : u ∈ Icc b.uL.toReal b.uU.toReal)
    (ha0_box : canonicalNegInward P ∈ Icc b.a0L.toReal b.a0U.toReal)
    (hα0 : (1 - (P (Ioi (0 : ℝ)) : ℝ)) * (∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P) =
      (1 - α) * Mixture.signNoiseBudget P)
    (hα1 : (P (Ioi (0 : ℝ)) : ℝ) * (∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P) =
      α * Mixture.signNoiseBudget P)
    (hku : 5 * (P (Ioi (0 : ℝ)) : ℝ) + signScaleH P * H = (k : ℝ) + u)
    {plI puI pI vlI vhI loI hiI lamI alI ahI alphaI ulI uhI sI srLoD srHiD : DInterval}
    {hlS hhS dCapS : SInt}
    (hplI : plI.mem b.pL.toReal) (hpuI : puI.mem b.pU.toReal)
    (hpI_all : ∀ x ∈ Icc b.pL.toReal b.pU.toReal, pI.mem x)
    (hvl_nn : NonnegDI vlI) (hs_nn : NonnegDI sI)
    (hvlI : vlI.mem (b.pL.toReal * (1 - b.pL.toReal)))
    (hvhI : vhI.mem (b.pU.toReal * (1 - b.pU.toReal)))
    (hv_ord : b.pL.toReal * (1 - b.pL.toReal) ≤
          (P (Ioi (0 : ℝ)) : ℝ) * (1 - (P (Ioi (0 : ℝ)) : ℝ)) ∧
        (P (Ioi (0 : ℝ)) : ℝ) * (1 - (P (Ioi (0 : ℝ)) : ℝ)) ≤
          b.pU.toReal * (1 - b.pU.toReal))
    (hlamI : lamI.mem (5 * Mixture.signNoiseBudget P))
    (hsI : sI.mem (Mixture.signNoiseBudget P))
    (hulI : ulI.mem b.uL.toReal) (huhI : uhI.mem b.uU.toReal)
    (hu_m : (⟨ulI.lo, uhI.hi⟩ : DInterval).mem u)
    (hsrL : DInterval.sqrtChecked (DInterval.add ⟨vlI.lo, vlI.lo⟩ ⟨sI.lo, sI.lo⟩) = some srLoD)
    (hsrH : DInterval.sqrtChecked (DInterval.add ⟨vhI.hi, vhI.hi⟩ ⟨sI.hi, sI.hi⟩) = some srHiD)
    (hsr_pg : (⟨srLoD.lo, srHiD.hi⟩ : DInterval).posGuard = true)
    (hh_ord : SInt.ble hlS hhS = true)
    (hhlS : hlS = SInt.max
      (DInterval.divPos (DInterval.sub (DInterval.add (DInterval.ofNat k) ⟨ulI.lo, uhI.hi⟩)
        (DInterval.mulNat 5 pI)) ⟨srLoD.lo, srHiD.hi⟩).lo
      (SInt.negate (DInterval.ofURat ⟨354927, 200000⟩).hi))
    (hhhS : hhS = SInt.min
      (DInterval.divPos (DInterval.sub (DInterval.add (DInterval.ofNat k) ⟨ulI.lo, uhI.hi⟩)
        (DInterval.mulNat 5 pI)) ⟨srLoD.lo, srHiD.hi⟩).hi
      (DInterval.ofURat ⟨354927, 200000⟩).hi)
    (hdCap : quadraticCapPanel039DI ⟨hlS, hhS⟩ = some dCapS)
    (hleaf : checkLeafStage3DI scoreCap k b cert
      plI puI pI vlI vhI loI hiI lamI alI ahI alphaI ulI uhI sI srLoD.lo srHiD.hi dCapS = true)
    (hloI : loI.mem b.lamL.toReal) (hhiI : hiI.mem hiU.toReal)
    (halI : alI.mem b.alL.toReal) (hahI : ahI.mem b.alU.toReal)
    (halphaI : alphaI.mem α)
    (hpuI_le1 : puI.hi.toReal ≤ 1)
    (hvh_q : vhI.hi.toReal ≤ 1 / 4) :
    Real.sqrt 5 / thirdAbsoluteMoment P *
      (rawSumCDF P 5 H - gaussianCDF (H / Real.sqrt 5)) ≤ scoreCap.toReal := by
  unfold checkLeafStage3DI at hleaf
  dsimp only at hleaf
  set one := DInterval.ofNat 1
  set o0S := (DInterval.sub
    (DInterval.mul (DInterval.ofURat ⟨17, 10⟩) ⟨srHiD.hi, srHiD.hi⟩) ⟨plI.lo, plI.lo⟩).hi
  set o1S := (DInterval.sub
    (DInterval.mul (DInterval.ofURat ⟨11, 5⟩) ⟨srHiD.hi, srHiD.hi⟩)
    (DInterval.sub one ⟨puI.hi, puI.hi⟩)).hi
  set o0 : DInterval := ⟨o0S, o0S⟩
  set o1 : DInterval := ⟨o1S, o1S⟩
  set ssLo : DInterval := ⟨sigma10DI.lo, sigma10DI.lo⟩
  set ssSub1 := DInterval.sub ssLo one
  set oneSubP := DInterval.sub one pI
  set mu3 := DInterval.mulNat 3 (DInterval.ofURat ⟨61663, 125000⟩)
  by_cases hpg6 : (o0.posGuard && o1.posGuard && ssSub1.posGuard &&
      pI.posGuard && oneSubP.posGuard && mu3.posGuard) = true
  · simp only [hpg6, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hleaf
    simp only [Bool.and_eq_true] at hpg6
    rcases hpg6 with ⟨⟨⟨⟨⟨ho0_pg, ho1_pg⟩, hss1_pg⟩, hpI_pg⟩, hosp_pg⟩, hmu3_pg⟩
    set ghI := DInterval.ofURat ⟨523583, 1000000⟩
    set priceLo := SInt.sub (SInt.max ssSub1.lo (DInterval.sub ssLo ghI).lo) dCapS
    set sq1 := (DInterval.sub (DInterval.ofNat 2)
      (DInterval.divPos (DInterval.mulNat 2 ⟨dCapS, dCapS⟩) ssSub1)).lo
    set sq2 := if SInt.blt SInt.zero priceLo then
        (DInterval.divPos (DInterval.mulNat 2 ⟨priceLo, priceLo⟩) mu3).lo
      else SInt.zero
    set sqLo := SInt.max SInt.zero (SInt.max sq1 sq2)
    cases hgap : DInterval.sqrtChecked ⟨sqLo, sqLo⟩ with
    | none => rw [hgap] at hleaf; simp at hleaf
    | some gapD =>
      rw [hgap] at hleaf; dsimp only at hleaf
      obtain ⟨g, hgL, hgR, _, ha0_nn, ha1_nn, ha0_sign, ha1_sign, ha_sum_eq,
              hB0_in, hB1_in, hsharp, hhp⟩ :=
        panel039_canonical_inward_props hP hcons
      subst hhlS hhhS
      obtain ⟨hsr_m, hdDef_le, hOut0, hOut1, hdS_ge⟩ :=
        leaf_phase_and_gap_sound hP hcons hsupp hm_hi hγ_hi hgL hgR hku
          (hplI.1.trans hp_box.1) (hp_box.2.trans hpuI.2) (hpI_all _ hp_box)
          (hvlI.1.trans hv_ord.1) (hv_ord.2.trans hvhI.2) hsI hu_m
          hsrL hsrH hsr_pg hh_ord hdCap hss1_pg hmu3_pg hgap
      set dS := (DInterval.sub one (DInterval.mul ⟨gapD.lo, gapD.lo⟩ ⟨srLoD.lo, srLoD.lo⟩)).hi
      set s0Init := DInterval.divPos (DInterval.mul sI (DInterval.sub one alphaI)) oneSubP
      set s1Init := DInterval.divPos (DInterval.mul sI alphaI) pI
      set sign0S := (DInterval.sub ⟨puI.hi, puI.hi⟩
        (DInterval.mul (DInterval.ofURat ⟨140613, 1000000⟩) ⟨srLoD.lo, srLoD.lo⟩)).hi
      set sign1S := (DInterval.sub (DInterval.sub one ⟨plI.lo, plI.lo⟩)
        (DInterval.mul (DInterval.ofURat ⟨105981, 500000⟩) ⟨srLoD.lo, srLoD.lo⟩)).hi
      set a0lS := SInt.max (DInterval.ofURat b.a0L).lo (DInterval.divPos ⟨s0Init.lo, s0Init.lo⟩ o0).lo
      set l1S := (DInterval.divPos ⟨s1Init.lo, s1Init.lo⟩ o1).lo
      set a0hS := SInt.min (SInt.min (DInterval.ofURat b.a0U).hi (SInt.sub dS l1S)) sign0S
      set a1InitS := SInt.min (SInt.sub dS a0lS) sign1S
      by_cases ha_ord : (SInt.ble a0lS a0hS && SInt.ble l1S a1InitS) = true
      · simp only [ha_ord, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hleaf
        set s0Hi1 := SInt.min s0Init.hi (DInterval.mul o0 ⟨a0hS, a0hS⟩).hi
        set s1Hi1 := SInt.min s1Init.hi (DInterval.mul o1 ⟨SInt.sub dS a0lS, SInt.sub dS a0lS⟩).hi
        by_cases hs1_ord : (SInt.ble s0Init.lo s0Hi1 && SInt.ble s1Init.lo s1Hi1) = true
        · simp only [hs1_ord, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hleaf
          set s0Mid : DInterval := ⟨s0Init.lo, s0Hi1⟩
          set s1Mid : DInterval := ⟨s1Init.lo, s1Hi1⟩
          cases hcuts : applySharpCutsDI plI puI vlI vhI sI s0Mid s1Mid
              a0lS l1S dS dCapS a0hS a1InitS cert.sharpCuts with
          | none => rw [hcuts] at hleaf; simp at hleaf
          | some aPair =>
            rcases aPair with ⟨a0S, a1S⟩
            rw [hcuts] at hleaf; dsimp (config := { zetaDelta := false }) only at hleaf
            set a0Pt : DInterval := ⟨a0S, a0S⟩
            set a1Pt : DInterval := ⟨a1S, a1S⟩
            set s0Hi2 := SInt.min s0Hi1 (DInterval.mul o0 a0Pt).hi
            set s1Hi2 := SInt.min s1Hi1 (DInterval.mul o1 a1Pt).hi
            by_cases hs2_ord : (SInt.ble s0Init.lo s0Hi2 && SInt.ble s1Init.lo s1Hi2 &&
                SInt.ble SInt.zero s0Init.lo && SInt.ble SInt.zero s1Init.lo) = true
            · simp only [hs2_ord, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hleaf
              simp only [Bool.and_eq_true] at hs2_ord
              rcases hs2_ord with ⟨⟨⟨_, _⟩, hs0_nn_b⟩, hs1_nn_b⟩
              set s0 : DInterval := ⟨s0Init.lo, s0Hi2⟩
              set s1 : DInterval := ⟨s1Init.lo, s1Hi2⟩
              have hp_pos : 0 < (P (Ioi (0 : ℝ)) : ℝ) :=
                (URat.toReal_pos_of_pos hpLp).trans_le hp_box.1
              have hq_pos : 0 < 1 - (P (Ioi (0 : ℝ)) : ℝ) := by linarith [hp_box.2, hpU25]
              obtain ⟨ha0_in, ha1_in, hs0_m, hs1_m⟩ :=
                leaf_inward_and_s01_sound hP ha0_nn ha1_nn ha0_sign ha1_sign
                  (ha_sum_eq.trans_le hdS_ge) hB0_in hB1_in hOut0 hOut1 hsharp
                  ha0_box ha0Lv ha0Uv hp_pos hq_pos
                  ⟨hplI.1.trans hp_box.1, hp_box.2.trans hpuI.2⟩
                  hpuI_le1
                  (hpI_all _ hp_box) (hvlI.1.trans hv_ord.1) (hv_ord.2.trans hvhI.2)
                  hsI halphaI hα0 hα1
                  ((DInterval.posGuard_iff ⟨srLoD.lo, srHiD.hi⟩).mp hsr_pg) hsr_m.1
                  ho0_pg ho1_pg hpI_pg hosp_pg hdDef_le hcuts hs0_nn_b hs1_nn_b
              set vlLo : DInterval := ⟨vlI.lo, vlI.lo⟩
              set vhHi : DInterval := ⟨vhI.hi, vhI.hi⟩
              cases hc0 : boundedCubicLoDI s0 a0S with
              | none => rw [hc0] at hleaf; simp at hleaf
              | some c0S =>
                rw [hc0] at hleaf
                cases hc1 : boundedCubicLoDI s1 a1S with
                | none => rw [hc1] at hleaf; simp at hleaf
                | some c1S =>
                  rw [hc1] at hleaf
                  cases hh3 : DInterval.sqrtChecked
                      (DInterval.pow (DInterval.add vhHi ⟨sI.hi, sI.hi⟩) 3) with
                  | none => rw [hh3] at hleaf; simp at hleaf
                  | some h3HiD =>
                    rw [hh3] at hleaf; dsimp (config := { zetaDelta := false }) only at hleaf
                    set h3HiPt : DInterval := ⟨h3HiD.hi, h3HiD.hi⟩
                    by_cases hh3_pg2 : (h3HiPt.posGuard && vlLo.posGuard) = true
                    · simp only [hh3_pg2, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hleaf
                      simp only [Bool.and_eq_true] at hh3_pg2
                      have ho0_pos : 0 < o0S.toReal := (DInterval.posGuard_iff o0).mp ho0_pg
                      have ho1_pos : 0 < o1S.toReal := (DInterval.posGuard_iff o1).mp ho1_pg
                      have hbdd0 : ∀ᵐ x ∂Mixture.negativeSignNoise P,
                          -o0S.toReal ≤ x ∧ x ≤ canonicalNegInward P := by
                        filter_upwards [hOut0, hB0_in] with x h1 h2; exact ⟨h1, h2⟩
                      have hbdd1 : ∀ᵐ x ∂Mixture.positiveSignNoise P,
                          -posNormInward P g.right ≤ x ∧ x ≤ o1S.toReal := by
                        filter_upwards [hB1_in, hOut1] with x h1 h2; exact ⟨h1, h2⟩
                      obtain ⟨hh3_hi, hrho_lo⟩ := leaf_rhoLo_sound hP
                        ⟨hplI.1.trans hp_box.1, hp_box.2.trans hpuI.2⟩
                        hvl_nn.lo_nonneg (hvlI.1.trans hv_ord.1) (hv_ord.2.trans hvhI.2)
                        hvh_q hsI hs0_m hs1_m ho0_pos.le ho1_pos.le ha0_nn ha1_nn
                        ha0_in.2 ha1_in.2 hbdd0 hbdd1 hc0 hc1 hh3 hh3_pg2.1
                      set qC0 := if SInt.blt c0S SInt.zero then DInterval.sub one ⟨plI.lo, plI.lo⟩
                                 else DInterval.sub one ⟨puI.hi, puI.hi⟩
                      set pC1 : DInterval := if SInt.blt c1S SInt.zero then ⟨puI.hi, puI.hi⟩
                                             else ⟨plI.lo, plI.lo⟩
                      set rawRho := DInterval.add
                        (DInterval.add
                          (DInterval.add
                            (DInterval.mul vlLo (DInterval.sub one (DInterval.mulNat 2 vlLo)))
                            (DInterval.mul (DInterval.mulNat 3 vlLo)
                              (DInterval.add ⟨s0.lo, s0.lo⟩ ⟨s1.lo, s1.lo⟩)))
                          (DInterval.mul qC0 ⟨c0S, c0S⟩))
                        (DInterval.mul pC1 ⟨c1S, c1S⟩)
                      set rhoLoS := SInt.max one.lo
                        (DInterval.divPos ⟨SInt.maxZero rawRho.lo, SInt.maxZero rawRho.lo⟩ h3HiPt).lo
                      split at hleaf
                      · exfalso
                        have hlt := (SInt.blt_iff_toReal_lt _ rhoLoS).mp hleaf
                        have hm := (DInterval.mem_ofURat (q := ⟨11, 10⟩) (by decide)).2
                        unfold URat.toReal at hm; norm_num at hm
                        linarith [hρ_hi, hrho_lo]
                      · have hs0_nn : 0 ≤ s0.lo.toReal := by
                          have hb := (SInt.ble_iff_toReal_le SInt.zero s0Init.lo).mp hs0_nn_b
                          rwa [SInt.toReal_zero] at hb
                        have hs1_nn : 0 ≤ s1.lo.toReal := by
                          have hb := (SInt.ble_iff_toReal_le SInt.zero s1Init.lo).mp hs1_nn_b
                          rwa [SInt.toReal_zero] at hb
                        exact checkLeafStage4DI_sound hP hρ_hi hcap_v hcap_nn hk
                          hpLp hpLv hpUv hpLU hpU25 hlamLv hhiUv hal0 halU1
                          hp_box hlam_box hα_box hu_box hα0 hα1 hku
                          hplI hpuI hpI_all hvl_nn.lo_nonneg hvlI hvhI hv_ord hvh_q
                          hloI hhiI hlamI halI hahI halphaI hs_nn.lo_nonneg hsI
                          hulI huhI hs0_nn hs0_m hs1_nn hs1_m ho0_pos ho1_pos ha0_nn ha1_nn
                          ha0_in ha1_in.2 (ha_sum_eq.trans_le hdS_ge) hOut0 hB0_in hB1_in hOut1
                          hdDef_le hh3_pg2.1 hh3_hi hrho_lo hhp hleaf
                    · simp [hh3_pg2] at hleaf
            · simp [hs2_ord] at hleaf
        · simp [hs1_ord] at hleaf
      · simp [ha_ord] at hleaf
  · simp [hpg6] at hleaf

attribute [local irreducible] checkLeafStage3DI

/-- **Leaf soundness (`checkPanel039LeafDI_sound`):**
any leaf `(k, b, cert)` passing `checkPanel039LeafDI scoreCap k b cert = true` proves
`Real.sqrt 5 / thirdAbsoluteMoment P * (rawSumCDF P 5 H - gaussianCDF (H / Real.sqrt 5)) ≤ scoreCap.toReal`
for every standardized law `P` and threshold `H` in `b` satisfying `Panel039ConservationPremise P H`
and the `n = 5` localization bounds. -/
theorem checkPanel039LeafDI_sound {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {H : ℝ} (hcons : Panel039ConservationPremise P H)
    (hsupp : ∀ᵐ x ∂(P : Measure ℝ), x ∈ Icc (-17 / 10 : ℝ) (11 / 5))
    (hm_hi : halfAbsMean P ≤ 61663 / 125000)
    (hγ_hi : thirdSignedMoment P ≤ 523583 / 1000000)
    (hρ_hi : thirdAbsoluteMoment P ≤ 11 / 10)
    (hlam_max : 5 * Mixture.signNoiseBudget P ≤ 188969 / 1000000)
    {scoreCap : URat} {k : Nat} {b : Box5} {cert : LeafCert} {α u : ℝ}
    (hα0 : (1 - (P (Ioi (0 : ℝ)) : ℝ)) * (∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P) =
      (1 - α) * Mixture.signNoiseBudget P)
    (hα1 : (P (Ioi (0 : ℝ)) : ℝ) * (∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P) =
      α * Mixture.signNoiseBudget P)
    (hku : 5 * (P (Ioi (0 : ℝ)) : ℝ) + signScaleH P * H = (k : ℝ) + u)
    (hb_mem : b.mem (P (Ioi (0 : ℝ)) : ℝ) (5 * Mixture.signNoiseBudget P) α u (canonicalNegInward P))
    (hleaf : checkPanel039LeafDI scoreCap k b cert = true) :
    Real.sqrt 5 / thirdAbsoluteMoment P *
      (rawSumCDF P 5 H - gaussianCDF (H / Real.sqrt 5)) ≤ scoreCap.toReal := by
  unfold checkPanel039LeafDI at hleaf
  by_cases hg0 : (scoreCap.pos && Nat.ble k 5 && b.valid) = true
  · simp only [hg0, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hleaf
    simp only [Bool.and_eq_true] at hg0
    rcases hg0 with ⟨⟨hcap_pos, hk_b⟩, hb_val⟩
    have hk : k ≤ 5 := Nat.le_of_ble_eq_true hk_b
    have hcap_v : scoreCap.valid = true := URat.valid_of_pos hcap_pos
    have hcap_nn : 0 ≤ scoreCap.toReal := scoreCap.toReal_nonneg
    obtain ⟨hpLp, hpLv, hpUv, hpLU, hpU25, hlamLv, hlamUv, _, halLv, halUv, hal0, _, halU1,
            huLv, huUv, _, _, _, ha0Lv, ha0Uv, _⟩ := box5_valid_props hb_val
    rcases hb_mem with ⟨hp_box, hlam_box0, hα_box, hu_box, ha0_box⟩
    by_cases hlam_gt : URat.ltVal ⟨188969, 1000000⟩ b.lamL = true
    · exfalso
      have hlt := URat.toReal_lt_of_ltVal rfl hlamLv hlam_gt
      have h18 : (⟨188969, 1000000⟩ : URat).toReal = 188969 / 1000000 := by
        unfold URat.toReal; norm_num
      rw [h18] at hlt
      linarith [hlam_box0.1, hlam_max]
    · simp only [hlam_gt, Bool.false_eq_true, ↓reduceIte] at hleaf
      set hiU : URat := if URat.leVal b.lamU ⟨188969, 1000000⟩ then b.lamU else ⟨188969, 1000000⟩
      have hhiUv : hiU.valid = true := by dsimp [hiU]; split_ifs <;> [exact hlamUv; rfl]
      have hlam_box : 5 * Mixture.signNoiseBudget P ∈ Icc b.lamL.toReal hiU.toReal := by
        refine ⟨hlam_box0.1, ?_⟩
        dsimp [hiU]; split_ifs
        · exact hlam_box0.2
        · unfold URat.toReal; norm_num; exact hlam_max
      set one := DInterval.ofNat 1
      set plI := DInterval.ofURat b.pL
      set puI := DInterval.ofURat b.pU
      set pI := DInterval.hullURat b.pL b.pU
      set vlI := DInterval.mul plI (DInterval.sub one plI)
      set vhI := DInterval.mul puI (DInterval.sub one puI)
      set loI := DInterval.ofURat b.lamL
      set hiI := DInterval.ofURat hiU
      set lamI := DInterval.hullURat b.lamL hiU
      set sI := DInterval.divNat lamI 5
      set alI := DInterval.ofURat b.alL
      set ahI := DInterval.ofURat b.alU
      set alphaI := DInterval.hullURat b.alL b.alU
      set ulI := DInterval.ofSRat b.uL
      set uhI := DInterval.ofSRat b.uU
      have hplI := DInterval.mem_ofURat hpLv
      have hpuI := DInterval.mem_ofURat hpUv
      have hpI_all : ∀ x ∈ Icc b.pL.toReal b.pU.toReal, pI.mem x :=
        fun _ hx => DInterval.mem_hullURat hpLv hpUv hx
      have hvlI : vlI.mem (b.pL.toReal * (1 - b.pL.toReal)) :=
        DInterval.mem_mul hplI (by simpa [one] using DInterval.mem_sub (DInterval.mem_ofNat 1) hplI)
      have hvhI : vhI.mem (b.pU.toReal * (1 - b.pU.toReal)) :=
        DInterval.mem_mul hpuI (by simpa [one] using DInterval.mem_sub (DInterval.mem_ofNat 1) hpuI)
      have hvl_nn : NonnegDI vlI := nonnegDI_mul (nonnegDI_ofURat b.pL)
        (nonnegDI_one_sub_ofURat hpLv (hpLU.trans hpU25))
      have hvh_nn : NonnegDI vhI := nonnegDI_mul (nonnegDI_ofURat b.pU)
        (nonnegDI_one_sub_ofURat hpUv hpU25)
      have hs_nn : NonnegDI sI := nonnegDI_divNat (nonnegDI_hullURat b.lamL hiU) 5
      have hv_ord : b.pL.toReal * (1 - b.pL.toReal) ≤
            (P (Ioi (0 : ℝ)) : ℝ) * (1 - (P (Ioi (0 : ℝ)) : ℝ)) ∧
          (P (Ioi (0 : ℝ)) : ℝ) * (1 - (P (Ioi (0 : ℝ)) : ℝ)) ≤
            b.pU.toReal * (1 - b.pU.toReal) :=
        ⟨pq_mono_below_half hp_box.1 (hp_box.2.trans (by linarith)),
         pq_mono_below_half hp_box.2 (by linarith)⟩
      have hlamI := DInterval.mem_hullURat hlamLv hhiUv hlam_box
      have hsI : sI.mem (Mixture.signNoiseBudget P) := by
        have hm := DInterval.mem_divNat hlamI (by decide : 1 ≤ 5)
        convert hm using 1; push_cast; ring
      have hulI := DInterval.mem_ofSRat huLv
      have huhI := DInterval.mem_ofSRat huUv
      have hu_m : (⟨ulI.lo, uhI.hi⟩ : DInterval).mem u :=
        ⟨hulI.1.trans hu_box.1, hu_box.2.trans huhI.2⟩
      split at hleaf
      · exact False.elim (leaf_emptyMean_absurd hP hcons hm_hi hvl_nn hvh_nn hs_nn
          hvlI hvhI hv_ord hsI hleaf)
      · cases hsrL : DInterval.sqrtChecked (DInterval.add ⟨vlI.lo, vlI.lo⟩ ⟨sI.lo, sI.lo⟩) with
        | none => rw [hsrL] at hleaf; simp at hleaf
        | some srLoD =>
          rw [hsrL] at hleaf
          cases hsrH : DInterval.sqrtChecked (DInterval.add ⟨vhI.hi, vhI.hi⟩ ⟨sI.hi, sI.hi⟩) with
          | none => rw [hsrH] at hleaf; simp at hleaf
          | some srHiD =>
            rw [hsrH] at hleaf; dsimp only at hleaf
            by_cases hsr_ord : SInt.ble ulI.lo uhI.hi = true
            · simp only [hsr_ord, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hleaf
              set sr : DInterval := ⟨srLoD.lo, srHiD.hi⟩
              cases hsr_pg : sr.posGuard with
              | false => rw [hsr_pg] at hleaf; simp at hleaf
              | true =>
                simp only [hsr_pg, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hleaf
                set hRaw := DInterval.divPos
                  (DInterval.sub (DInterval.add (DInterval.ofNat k) ⟨ulI.lo, uhI.hi⟩)
                    (DInterval.mulNat 5 pI)) sr
                set hMaxHi := (DInterval.ofURat ⟨354927, 200000⟩).hi
                set hlS := SInt.max hRaw.lo (SInt.negate hMaxHi)
                set hhS := SInt.min hRaw.hi hMaxHi
                have hH_mem_phase : hlS.toReal ≤ H ∧ H ≤ hhS.toReal := by
                  have hw : (P (Ioi (0 : ℝ))ᶜ : ℝ) + (P (Ioi (0 : ℝ)) : ℝ) = 1 := by
                    exact_mod_cast Mixture.partition_masses_add P (Ioi 0) measurableSet_Ioi
                  have hh_eq : signScaleH P =
                      Real.sqrt ((P (Ioi (0 : ℝ)) : ℝ) * (1 - (P (Ioi (0 : ℝ)) : ℝ)) +
                        Mixture.signNoiseBudget P) := by
                    rw [signScaleH_eq_sqrt_totalVariance hP]; unfold Mixture.signTotalVariance
                    rw [show (P (Ioi (0 : ℝ))ᶜ : ℝ) = 1 - (P (Ioi (0 : ℝ)) : ℝ) by linarith]
                  have hsr_m : sr.mem (signScaleH P) := by
                    rw [hh_eq]
                    exact ⟨(DInterval.mem_sqrtChecked hsrL
                              (DInterval.mem_add (pt_mem vlI.lo) (pt_mem sI.lo))).1.trans
                            (Real.sqrt_le_sqrt (by linarith [hvlI.1, hv_ord.1, hsI.1])),
                           (Real.sqrt_le_sqrt (by linarith [hvhI.2, hv_ord.2, hsI.2])).trans
                            (DInterval.mem_sqrtChecked hsrH
                              (DInterval.mem_add (pt_mem vhI.hi) (pt_mem sI.hi))).2⟩
                  have hH_eq : H = ((k : ℝ) + u - 5 * (P (Ioi (0 : ℝ)) : ℝ)) / signScaleH P := by
                    field_simp [(signScaleH_pos hP).ne']; linarith [hku]
                  have hhR := DInterval.mem_divPos hsr_pg
                    (DInterval.mem_sub (DInterval.mem_add (DInterval.mem_ofNat k) hu_m)
                      (DInterval.mem_mulNat 5 (hpI_all _ hp_box))) hsr_m
                  rw [Nat.cast_ofNat, ← hH_eq] at hhR
                  have hm := (DInterval.mem_ofURat (q := ⟨354927, 200000⟩) (by decide)).2
                  unfold URat.toReal at hm; norm_num at hm
                  obtain ⟨habs1, habs2⟩ := abs_le.mp (hcons.abs_H_le.trans hm)
                  refine ⟨?_, ?_⟩
                  · dsimp [hlS]; rw [SInt.toReal_max, SInt.toReal_negate]; exact max_le hhR.1 habs1
                  · dsimp [hhS]; rw [SInt.toReal_min]; exact le_min hhR.2 habs2
                split at hleaf
                · exfalso
                  have hlt := (SInt.blt_iff_toReal_lt hhS hlS).mp hleaf
                  linarith [hH_mem_phase.1, hH_mem_phase.2]
                · by_cases hh_ord : SInt.ble hlS hhS = true
                  · simp only [hh_ord, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hleaf
                    cases hdCap : quadraticCapPanel039DI ⟨hlS, hhS⟩ with
                    | none => rw [hdCap] at hleaf; simp at hleaf
                    | some dCapS =>
                      rw [hdCap] at hleaf; dsimp only at hleaf
                      exact checkLeafStage3DI_sound hP hcons hsupp hm_hi hγ_hi hρ_hi
                        hcap_v hcap_nn hk hpLp hpLv hpUv hpLU hpU25 hlamLv hhiUv
                        hal0 halU1 ha0Lv ha0Uv hp_box hlam_box hα_box hu_box ha0_box
                        hα0 hα1 hku hplI hpuI hpI_all hvl_nn hs_nn hvlI hvhI hv_ord hlamI hsI
                        hulI huhI hu_m hsrL hsrH hsr_pg hh_ord rfl rfl hdCap hleaf
                        (DInterval.mem_ofURat hlamLv) (DInterval.mem_ofURat hhiUv)
                        (DInterval.mem_ofURat halLv) (DInterval.mem_ofURat halUv)
                        (DInterval.mem_hullURat halLv halUv hα_box)
                        (ofURat_hi_lt_one_of_le_two_fifths hpUv hpU25).le
                        (vhI_hi_le_one_fourth hpUv hpU25)
                  · simp [hh_ord] at hleaf
            · simp [hsr_ord] at hleaf
  · simp [hg0] at hleaf

/-- **Subdivision soundness (`splitBox5Checked_sound`):**
any split passing `splitBox5Checked curBox axis cut = some (lBox, rBox)` covers `curBox.mem`
by `lBox.mem ∨ rBox.mem`. -/
theorem splitBox5Checked_sound {curBox lBox rBox : Box5} {axis : Nat} {cut : SRat}
    {p lam α u a0 : ℝ}
    (hsplit : splitBox5Checked curBox axis cut = some (lBox, rBox))
    (hmem : curBox.mem p lam α u a0) :
    lBox.mem p lam α u a0 ∨ rBox.mem p lam α u a0 := by
  unfold splitBox5Checked at hsplit
  cases hcv : cut.valid with
  | false => rw [hcv] at hsplit; simp at hsplit
  | true =>
    simp only [hcv, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hsplit
    rcases hmem with ⟨hp, hlam, hα, hu, ha0⟩
    rcases axis with _ | _ | _ | _ | _ | axis
    · by_cases hcn : (!cut.neg) = true
      · simp only [hcn, ↓reduceIte] at hsplit
        by_cases hord : (URat.ltVal curBox.pL ⟨cut.num, cut.den⟩ &&
            URat.ltVal ⟨cut.num, cut.den⟩ curBox.pU) = true
        · simp only [hord, ↓reduceIte] at hsplit
          injection hsplit with h'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj h'
          rcases le_total p (⟨cut.num, cut.den⟩ : URat).toReal with h1 | h2
          · exact Or.inl ⟨⟨hp.1, h1⟩, hlam, hα, hu, ha0⟩
          · exact Or.inr ⟨⟨h2, hp.2⟩, hlam, hα, hu, ha0⟩
        · simp [hord] at hsplit
      · simp [hcn] at hsplit
    · by_cases hcn : (!cut.neg) = true
      · simp only [hcn, ↓reduceIte] at hsplit
        by_cases hord : (URat.ltVal curBox.lamL ⟨cut.num, cut.den⟩ &&
            URat.ltVal ⟨cut.num, cut.den⟩ curBox.lamU) = true
        · simp only [hord, ↓reduceIte] at hsplit
          injection hsplit with h'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj h'
          rcases le_total lam (⟨cut.num, cut.den⟩ : URat).toReal with h1 | h2
          · exact Or.inl ⟨hp, ⟨hlam.1, h1⟩, hα, hu, ha0⟩
          · exact Or.inr ⟨hp, ⟨h2, hlam.2⟩, hα, hu, ha0⟩
        · simp [hord] at hsplit
      · simp [hcn] at hsplit
    · by_cases hcn : (!cut.neg) = true
      · simp only [hcn, ↓reduceIte] at hsplit
        by_cases hord : (URat.ltVal curBox.alL ⟨cut.num, cut.den⟩ &&
            URat.ltVal ⟨cut.num, cut.den⟩ curBox.alU) = true
        · simp only [hord, ↓reduceIte] at hsplit
          injection hsplit with h'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj h'
          rcases le_total α (⟨cut.num, cut.den⟩ : URat).toReal with h1 | h2
          · exact Or.inl ⟨hp, hlam, ⟨hα.1, h1⟩, hu, ha0⟩
          · exact Or.inr ⟨hp, hlam, ⟨h2, hα.2⟩, hu, ha0⟩
        · simp [hord] at hsplit
      · simp [hcn] at hsplit
    · by_cases hord : (SRat.ltVal curBox.uL cut && SRat.ltVal cut curBox.uU) = true
      · simp only [hord, ↓reduceIte] at hsplit
        injection hsplit with h'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj h'
        rcases le_total u cut.toReal with h1 | h2
        · exact Or.inl ⟨hp, hlam, hα, ⟨hu.1, h1⟩, ha0⟩
        · exact Or.inr ⟨hp, hlam, hα, ⟨h2, hu.2⟩, ha0⟩
      · simp [hord] at hsplit
    · by_cases hcn : (!cut.neg) = true
      · simp only [hcn, ↓reduceIte] at hsplit
        by_cases hord : (URat.ltVal curBox.a0L ⟨cut.num, cut.den⟩ &&
            URat.ltVal ⟨cut.num, cut.den⟩ curBox.a0U) = true
        · simp only [hord, ↓reduceIte] at hsplit
          injection hsplit with h'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj h'
          rcases le_total a0 (⟨cut.num, cut.den⟩ : URat).toReal with h1 | h2
          · exact Or.inl ⟨hp, hlam, hα, hu, ⟨ha0.1, h1⟩⟩
          · exact Or.inr ⟨hp, hlam, hα, hu, ⟨h2, ha0.2⟩⟩
        · simp [hord] at hsplit
      · simp [hcn] at hsplit
    · simp at hsplit

/-- **Tree soundness (`checkCountTreeAux_sound`):**
structural induction over `tree : CountTree` combining `splitBox5Checked_sound` and
`checkPanel039LeafDI_sound`. -/
theorem checkCountTreeAux_sound {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {H : ℝ} (hcons : Panel039ConservationPremise P H)
    (hsupp : ∀ᵐ x ∂(P : Measure ℝ), x ∈ Icc (-17 / 10 : ℝ) (11 / 5))
    (hm_hi : halfAbsMean P ≤ 61663 / 125000)
    (hγ_hi : thirdSignedMoment P ≤ 523583 / 1000000)
    (hρ_hi : thirdAbsoluteMoment P ≤ 11 / 10)
    (hlam_max : 5 * Mixture.signNoiseBudget P ≤ 188969 / 1000000)
    {scoreCap : URat} {k : Nat} {α u : ℝ}
    (hα0 : (1 - (P (Ioi (0 : ℝ)) : ℝ)) * (∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P) =
      (1 - α) * Mixture.signNoiseBudget P)
    (hα1 : (P (Ioi (0 : ℝ)) : ℝ) * (∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P) =
      α * Mixture.signNoiseBudget P)
    (hku : 5 * (P (Ioi (0 : ℝ)) : ℝ) + signScaleH P * H = (k : ℝ) + u) :
    ∀ (tree : CountTree) {curBox : Box5},
      curBox.mem (P (Ioi (0 : ℝ)) : ℝ) (5 * Mixture.signNoiseBudget P) α u (canonicalNegInward P) →
      checkCountTreeAux scoreCap k curBox tree = true →
      Real.sqrt 5 / thirdAbsoluteMoment P *
        (rawSumCDF P 5 H - gaussianCDF (H / Real.sqrt 5)) ≤ scoreCap.toReal
  | .leaf box cert, curBox, hmem, htree => by
    unfold checkCountTreeAux at htree
    simp only [Bool.and_eq_true] at htree
    cases hleaf : checkPanel039LeafDI scoreCap k curBox cert with
    | false => rw [hleaf] at htree; simp [forceCountBool] at htree
    | true =>
      exact checkPanel039LeafDI_sound hP hcons hsupp hm_hi hγ_hi hρ_hi hlam_max
        hα0 hα1 hku hmem hleaf
  | .split axis cut left right, curBox, hmem, htree => by
    unfold checkCountTreeAux at htree
    cases hsp : splitBox5Checked curBox axis cut with
    | none => rw [hsp] at htree; simp at htree
    | some lr =>
      rcases lr with ⟨lBox, rBox⟩
      rw [hsp] at htree; dsimp only at htree
      cases hokL : checkCountTreeAux scoreCap k lBox left with
      | false => rw [hokL] at htree; simp [forceCountBool] at htree
      | true =>
        rw [hokL] at htree
        simp only [forceCountBool, Bool.cond_true, ↓reduceIte] at htree
        cases hokR : checkCountTreeAux scoreCap k rBox right with
        | false => rw [hokR] at htree; simp at htree
        | true =>
          rcases splitBox5Checked_sound hsp hmem with hmemL | hmemR
          · exact checkCountTreeAux_sound hP hcons hsupp hm_hi hγ_hi hρ_hi hlam_max
              hα0 hα1 hku left hmemL hokL
          · exact checkCountTreeAux_sound hP hcons hsupp hm_hi hγ_hi hρ_hi hlam_max
              hα0 hα1 hku right hmemR hokR

/-- **Complete 6-root forest soundness (`checkPanel039Forest_sound`):**
any 6-root forest `roots` passing `checkPanel039Forest scoreCap roots = true` proves the
Berry–Esseen score bound across all nearest counts `k ≤ 5` on `panel039RootBox`. -/
theorem checkPanel039Forest_sound {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {H : ℝ} (hcons : Panel039ConservationPremise P H)
    (hsupp : ∀ᵐ x ∂(P : Measure ℝ), x ∈ Icc (-17 / 10 : ℝ) (11 / 5))
    (hm_hi : halfAbsMean P ≤ 61663 / 125000)
    (hγ_hi : thirdSignedMoment P ≤ 523583 / 1000000)
    (hρ_hi : thirdAbsoluteMoment P ≤ 11 / 10)
    (hlam_max : 5 * Mixture.signNoiseBudget P ≤ 188969 / 1000000)
    {scoreCap : URat} {roots : List (Nat × CountTree)}
    (hforest : checkPanel039Forest scoreCap roots = true)
    {k : Nat} (hk : k ≤ 5) {α u : ℝ}
    (hα0 : (1 - (P (Ioi (0 : ℝ)) : ℝ)) * (∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P) =
      (1 - α) * Mixture.signNoiseBudget P)
    (hα1 : (P (Ioi (0 : ℝ)) : ℝ) * (∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P) =
      α * Mixture.signNoiseBudget P)
    (hku : 5 * (P (Ioi (0 : ℝ)) : ℝ) + signScaleH P * H = (k : ℝ) + u)
    (hroot : panel039RootBox.mem (P (Ioi (0 : ℝ)) : ℝ) (5 * Mixture.signNoiseBudget P)
      α u (canonicalNegInward P)) :
    Real.sqrt 5 / thirdAbsoluteMoment P *
      (rawSumCDF P 5 H - gaussianCDF (H / Real.sqrt 5)) ≤ scoreCap.toReal := by
  unfold checkPanel039Forest at hforest
  match roots with
  | [(k0, t0), (k1, t1), (k2, t2), (k3, t3), (k4, t4), (k5, t5)] =>
    simp only [Bool.and_eq_true] at hforest
    rcases hforest with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, _⟩, ht0⟩, ht1⟩, ht2⟩, ht3⟩, ht4⟩, ht5⟩
    rcases k with _ | _ | _ | _ | _ | _ | k
    · exact checkCountTreeAux_sound hP hcons hsupp hm_hi hγ_hi hρ_hi hlam_max
        hα0 hα1 hku t0 hroot ht0
    · exact checkCountTreeAux_sound hP hcons hsupp hm_hi hγ_hi hρ_hi hlam_max
        hα0 hα1 hku t1 hroot ht1
    · exact checkCountTreeAux_sound hP hcons hsupp hm_hi hγ_hi hρ_hi hlam_max
        hα0 hα1 hku t2 hroot ht2
    · exact checkCountTreeAux_sound hP hcons hsupp hm_hi hγ_hi hρ_hi hlam_max
        hα0 hα1 hku t3 hroot ht3
    · exact checkCountTreeAux_sound hP hcons hsupp hm_hi hγ_hi hρ_hi hlam_max
        hα0 hα1 hku t4 hroot ht4
    · exact checkCountTreeAux_sound hP hcons hsupp hm_hi hγ_hi hρ_hi hlam_max
        hα0 hα1 hku t5 hroot ht5
    · omega
  | [] => simp at hforest
  | [_] => simp at hforest
  | [_, _] => simp at hforest
  | [_, _, _] => simp at hforest
  | [_, _, _, _] => simp at hforest
  | [_, _, _, _, _] => simp at hforest
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ => simp at hforest

end BerryEsseen

end
