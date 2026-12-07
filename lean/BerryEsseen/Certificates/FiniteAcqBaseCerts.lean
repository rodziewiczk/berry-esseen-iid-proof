module

public import BerryEsseen.Certificates.FiniteAcqDefs
public import BerryEsseen.Certificates.DirectSupportChecker
public import BerryEsseen.Certificates.FiveGeneralInitialCerts
public import BerryEsseen.Probability.SeparatedPairEvent
import all BerryEsseen.Certificates.DirectSupportChecker
import all BerryEsseen.Certificates.FiveCount002InitialCerts
import all BerryEsseen.Certificates.FiveGeneralInitialCerts
import all BerryEsseen.Analysis.Floor40CentralTransfer

/-!
# Real Soundness of Band Support Tables and Base `DInterval` Fourier Evaluators (`FiniteAcqBaseCerts`)

Proves complete real soundness for:

1. **Sample-size band support tables and signed support rays**:
   `checkScaleBoundsNat_sound`, `checkScaleBoundsBandNat_sound`, `evalDirectSupportBoundsBand_sound`,
   `lookupSupportBandTable_sound`, `checkSignedSupportRayDI_sound`,
   `checkSignedSupportRayPosWithTable_sound`, and `checkSignedSupportRayNegWithTable_sound`.
2. **General-floor `DInterval` HIGH-frequency and sixth-moment Fourier evaluators**:
   `evalS3DI_sound`, `evalS5DI_sound`, `ratTailDI_sound`, `highPriceOneDI_sound`,
   `highBestDI_sound`, and `sixthDI_sound`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators Real

namespace BerryEsseen
namespace FiniteAcq

/-! ## 1. Band Support Tables and Signed Support-Ray Soundness -/

theorem ptFA_mem (s : SInt) : (ptFA s).mem s.toReal := ⟨le_rfl, le_rfl⟩

theorem letFun_eq_elim {α β : Type*} {v : α} {f : α → β} {y : β}
    (h : (have x := v; f x) = y) : f v = y := h

theorem bind_opt_eq_some {α β : Type*} {o : Option α} {f : α → Option β} {y : β}
    (h : (match o with | none => none | some x => f x) = some y) :
    ∃ x, o = some x ∧ f x = some y := by
  cases o with
  | none => cases h
  | some x => exact ⟨x, rfl, h⟩

theorem bind_opt2_eq_some {α₁ α₂ β : Type*} {o₁ : Option α₁} {o₂ : Option α₂}
    {f : α₁ → α₂ → Option β} {y : β}
    (h : (match o₁, o₂ with | some x₁, some x₂ => f x₁ x₂ | _, _ => none) = some y) :
    ∃ x₁ x₂, o₁ = some x₁ ∧ o₂ = some x₂ ∧ f x₁ x₂ = some y := by
  cases o₁ with
  | none => cases h
  | some x₁ =>
    cases o₂ with
    | none => cases h
    | some x₂ => exact ⟨x₁, x₂, rfl, rfl, h⟩

theorem posGuard_ofNat_ge1 {k : Nat} (hk : 1 ≤ k) :
    (DInterval.ofNat k).posGuard = true := by
  rw [DInterval.posGuard_iff, DInterval.toReal_ofNat_lo]
  exact_mod_cast (by omega : 0 < k)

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
        have hm_mem := mem_expNeg64Checked he (ptFA_mem mLo)
        have hm_le : mLo.toReal ≤ u := by
          dsimp [mLo]; rw [SInt.toReal_min]
          exact (min_le_left _ _).trans hu.1
        refine ⟨?_, ?_⟩
        · dsimp only; rw [SInt.toReal_zero]; exact (Real.exp_pos (-u)).le
        · dsimp only
          exact (Real.exp_le_exp.mpr (neg_le_neg hm_le)).trans hm_mem.2
  · simp [hg] at h

def NonnegDI (a : DInterval) : Prop :=
  a.lo.neg = false ∧ a.hi.neg = false

theorem NonnegDI.lo_nonneg {a : DInterval} (ha : NonnegDI a) : 0 ≤ a.lo.toReal := by
  unfold SInt.toReal SInt.toInt
  rw [ha.1]
  simp only [Bool.false_eq_true, ↓reduceIte, Int.cast_natCast]
  positivity

theorem nonnegDI_ofNat (n : Nat) : NonnegDI (DInterval.ofNat n) := ⟨rfl, rfl⟩

theorem nonnegDI_ofURat (q : URat) : NonnegDI (DInterval.ofURat q) := by
  unfold DInterval.ofURat; exact ⟨rfl, rfl⟩

theorem nonnegDI_mul {a b : DInterval} (ha : NonnegDI a) (hb : NonnegDI b) :
    NonnegDI (DInterval.mul a b) := by
  unfold DInterval.mul
  rw [ha.1, ha.2, hb.1, hb.2]
  exact ⟨rfl, rfl⟩

theorem nonnegDI_invPos (a : DInterval) : NonnegDI (DInterval.invPos a) := by
  unfold DInterval.invPos; exact ⟨rfl, rfl⟩

theorem nonnegDI_divPos_any {a : DInterval} (ha : NonnegDI a) (b : DInterval) :
    NonnegDI (DInterval.divPos a b) :=
  nonnegDI_mul ha (nonnegDI_invPos b)

theorem nonnegDI_add_any {a b : DInterval} (ha : NonnegDI a) (hb : NonnegDI b) :
    NonnegDI (DInterval.add a b) := by
  unfold DInterval.add SInt.add
  rw [ha.1, ha.2, hb.1, hb.2]
  exact ⟨rfl, rfl⟩

theorem nonnegDI_pt_of_pos {s : SInt} (hs : 0 < s.toReal) : NonnegDI (ptFA s) := by
  have hnf : s.neg = false := by
    rcases s with ⟨neg, mag⟩
    cases neg
    · rfl
    · exfalso
      unfold SInt.toReal SInt.toInt at hs
      simp only [↓reduceIte, Int.cast_neg, Int.cast_natCast, neg_div] at hs
      have : 0 ≤ (mag : ℝ) / (prawitzGridScale : ℝ) := by positivity
      linarith
  exact ⟨hnf, hnf⟩

theorem mul_ofURat_pt_lo_nonneg (q : URat) {bS : SInt} (hb : 0 ≤ bS.toReal) :
    0 ≤ (DInterval.mul (DInterval.ofURat q) (ptFA bS)).lo.toReal := by
  have hq : NonnegDI (DInterval.ofURat q) := nonnegDI_ofURat q
  rcases bS with ⟨bneg, bmag⟩
  cases bneg
  · exact (nonnegDI_mul hq ⟨rfl, rfl⟩).lo_nonneg
  · have hb0 : bmag = 0 := by
      unfold SInt.toReal SInt.toInt at hb
      simp only [↓reduceIte, Int.cast_neg, Int.cast_natCast, neg_div] at hb
      have hle : (bmag : ℝ) / (prawitzGridScale : ℝ) ≤ 0 := by linarith
      have hge : 0 ≤ (bmag : ℝ) / (prawitzGridScale : ℝ) := by positivity
      have heq0 : (bmag : ℝ) = 0 :=
        (div_eq_zero_iff.mp (le_antisymm hle hge)).resolve_right prawitzGridScale_pos.ne'
      exact_mod_cast heq0
    subst hb0
    unfold DInterval.mul ptFA SInt.toReal SInt.toInt scaleCeil
    rw [hq.1, hq.2]
    simp

private theorem mulNat2_p2_posGuard :
    (DInterval.mulNat 2 (DInterval.sq (DInterval.ofURat ⟨333, 106⟩))).posGuard = true := by decide

private theorem mulNat2_b2_posGuard :
    (DInterval.mulNat 2 (DInterval.ofURat ⟨81, 100⟩)).posGuard = true := by decide

private theorem sint_min_eq_or (a b : SInt) :
    SInt.min a b = a ∨ SInt.min a b = b := by
  unfold SInt.min
  split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]

section IrreducibleBase

attribute [local irreducible]
  DInterval.add DInterval.sub DInterval.mul DInterval.mulNat DInterval.divNat
  DInterval.divPos DInterval.invPos DInterval.sq DInterval.pow DInterval.neg DInterval.sqrtChecked
  DInterval.ofURat DInterval.ofSRat DInterval.ofNat DInterval.posGuard
  SInt.ble SInt.blt SInt.max SInt.min SInt.maxZero SInt.negate SInt.absVal
  sigma10DI sqrt5DI

/-- Soundness of `checkScaleBoundsNat n S e = true`. -/
theorem checkScaleBoundsNat_sound {n : Nat} {S e : URat}
    (h : checkScaleBoundsNat n S e = true) :
    2 ≤ n ∧ S.valid = true ∧ e.valid = true ∧
      supportScale (n : ℝ) ≤ S.toReal ∧ supportScaleExcess (n : ℝ) ≤ e.toReal := by
  unfold checkScaleBoundsNat at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨hn_b, hSv⟩, hev⟩, hS_nat⟩, he_nat⟩
  have hn2 : 2 ≤ n := Nat.le_of_ble_eq_true hn_b
  have hnR1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hnR_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hnm1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hSden_pos : (0 : ℝ) < (S.den : ℝ) := S.den_pos_of_valid hSv
  have heden_pos : (0 : ℝ) < (e.den : ℝ) := e.den_pos_of_valid hev
  have hS_le : supportScale (n : ℝ) ≤ S.toReal := by
    have hnat := Nat.le_of_ble_eq_true hS_nat
    have hreal : (n : ℝ) * ((S.den : ℝ) * (S.den : ℝ)) ≤
        ((n : ℝ) - 1) * ((S.num : ℝ) * (S.num : ℝ)) := by
      have h0 : ((Nat.mul n (Nat.mul S.den S.den) : ℕ) : ℝ) ≤
          ((Nat.mul (Nat.sub n 1) (Nat.mul S.num S.num) : ℕ) : ℝ) := by exact_mod_cast hnat
      simp only [Nat.mul_eq, Nat.sub_eq] at h0
      push_cast [Nat.cast_sub (by omega : 1 ≤ n)] at h0
      exact h0
    have hsq : supportScale (n : ℝ) ^ 2 ≤ S.toReal ^ 2 := by
      unfold URat.toReal
      rw [supportScale_sq hnR1, div_pow, div_le_div_iff₀ hnm1_pos (sq_pos_of_pos hSden_pos)]
      nlinarith only [hreal]
    have hnn := S.toReal_nonneg
    nlinarith [supportScale_pos hnR1]
  have he_le : supportScaleExcess (n : ℝ) ≤ e.toReal := by
    have hnat := Nat.le_of_ble_eq_true he_nat
    have hreal : 4 * ((n : ℝ) * ((n : ℝ) * (n : ℝ)) * ((e.den : ℝ) * (e.den : ℝ))) ≤
        ((n : ℝ) - 1) * (((2 * (n : ℝ) + 1) * (e.den : ℝ) + 2 * (e.num : ℝ)) *
          ((2 * (n : ℝ) + 1) * (e.den : ℝ) + 2 * (e.num : ℝ))) := by
      have h0 : ((4 * (n * (n * n) * (e.den * e.den)) : ℕ) : ℝ) ≤
          (((n - 1) * (((2 * n + 1) * e.den + 2 * e.num) *
            ((2 * n + 1) * e.den + 2 * e.num)) : ℕ) : ℝ) := by
        exact_mod_cast (show 4 * (n * (n * n) * (e.den * e.den)) ≤
          (n - 1) * (((2 * n + 1) * e.den + 2 * e.num) *
            ((2 * n + 1) * e.den + 2 * e.num)) from hnat)
      push_cast [Nat.cast_sub (by omega : 1 ≤ n)] at h0
      exact h0
    set rhs := ((2 * (n : ℝ) + 1) * (e.den : ℝ) + 2 * (e.num : ℝ)) / (2 * (n : ℝ) * (e.den : ℝ))
    have hrhs_nn : 0 ≤ rhs := by dsimp [rhs]; positivity
    have hsq : supportScale (n : ℝ) ^ 2 ≤ rhs ^ 2 := by
      dsimp [rhs]
      rw [supportScale_sq hnR1, div_pow, div_le_div_iff₀ hnm1_pos (by positivity)]
      nlinarith only [hreal]
    have hsn : supportScale (n : ℝ) ≤ rhs := by nlinarith [supportScale_pos hnR1]
    have hmul := mul_le_mul_of_nonneg_left hsn hnR_pos.le
    have hcancel : (n : ℝ) * rhs = (n : ℝ) + 1 / 2 + e.toReal := by
      dsimp [rhs]; unfold URat.toReal
      field_simp [hnR_pos.ne', heden_pos.ne']
    rw [hcancel] at hmul
    unfold supportScaleExcess
    linarith only [hmul]
  exact ⟨hn2, hSv, hev, hS_le, he_le⟩

private theorem checkScaleBoundsBandAux_sound :
    ∀ (rem cur : Nat) {S e : URat},
      checkScaleBoundsBandAux cur rem S e = true →
      ∀ n : Nat, cur ≤ n → n ≤ cur + rem →
        2 ≤ n ∧ S.valid = true ∧ e.valid = true ∧
          supportScale (n : ℝ) ≤ S.toReal ∧ supportScaleExcess (n : ℝ) ≤ e.toReal
  | 0, cur, S, e, h, n, hlo, hhi => by
      simp only [checkScaleBoundsBandAux, Bool.and_true] at h
      have hEq : n = cur := by omega
      subst hEq
      exact checkScaleBoundsNat_sound h
  | rem' + 1, cur, S, e, h, n, hlo, hhi => by
      simp only [checkScaleBoundsBandAux, Bool.and_eq_true] at h
      rcases eq_or_lt_of_le hlo with rfl | hgt
      · exact checkScaleBoundsNat_sound h.1
      · exact checkScaleBoundsBandAux_sound rem' (Nat.add cur 1) h.2 n
          (by change cur + 1 ≤ n; omega) (by change n ≤ (cur + 1) + rem'; omega)

/-- Soundness of `checkScaleBoundsBandNat nLo nHi S e = true`. -/
theorem checkScaleBoundsBandNat_sound {nLo nHi n : Nat} {S e : URat}
    (h : checkScaleBoundsBandNat nLo nHi S e = true)
    (hlo : nLo ≤ n) (hhi : n ≤ nHi) :
    2 ≤ n ∧ S.valid = true ∧ e.valid = true ∧
      supportScale (n : ℝ) ≤ S.toReal ∧ supportScaleExcess (n : ℝ) ≤ e.toReal := by
  unfold checkScaleBoundsBandNat at h
  simp only [Bool.and_eq_true] at h
  have hle : nLo ≤ nHi := Nat.le_of_ble_eq_true h.1.2
  exact checkScaleBoundsBandAux_sound (Nat.sub nHi nLo) nLo h.2 n hlo (by change n ≤ nLo + (nHi - nLo); omega)

private theorem evalDirectSupportBoundsBandAux_sound :
    ∀ (rem cur : Nat) {m R40 H0 : Nat} {accP accN upOut unOut : SInt},
      evalDirectSupportBoundsBandAux m cur rem R40 H0 accP accN = some (upOut, unOut) →
      accP.toReal ≤ upOut.toReal ∧ accN.toReal ≤ unOut.toReal ∧
        (∀ n : Nat, cur + 1 ≤ n → n ≤ cur + rem →
          (∀ H : ℝ, predecessorGaussianTerm n H ((R40 : ℝ) / 40) ≤ upOut.toReal) ∧
          (∀ H : ℝ, -predecessorGaussianTerm n H ((R40 : ℝ) / 40) ≤ unOut.toReal))
  | 0, cur, m, R40, H0, accP, accN, upOut, unOut, h => by
      simp only [evalDirectSupportBoundsBandAux, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨le_rfl, le_rfl, fun n h1 h2 => by omega⟩
  | rem' + 1, cur, m, R40, H0, accP, accN, upOut, unOut, h => by
      unfold evalDirectSupportBoundsBandAux at h
      dsimp only at h
      cases hm : evalDirectSupportBoundsMesh m (Nat.add cur 1) R40 H0 with
      | none => rw [hm] at h; cases h
      | some p =>
        rcases p with ⟨up, un⟩
        rw [hm] at h
        obtain ⟨_, _, hup, hun⟩ := evalDirectSupportBoundsMesh_sound hm
        obtain ⟨hP_le, hN_le, hrest⟩ := evalDirectSupportBoundsBandAux_sound rem' (Nat.add cur 1) h
        rw [SInt.toReal_max] at hP_le
        rw [SInt.toReal_max] at hN_le
        refine ⟨(le_max_left _ _).trans hP_le, (le_max_left _ _).trans hN_le, fun n h1 h2 => ?_⟩
        rcases eq_or_lt_of_le h1 with rfl | hgt
        · exact ⟨fun H => (hup H).trans ((le_max_right _ _).trans hP_le),
            fun H => (hun H).trans ((le_max_right _ _).trans hN_le)⟩
        · exact hrest n (by change (cur + 1) + 1 ≤ n; omega) (by change n ≤ (cur + 1) + rem'; omega)

/-- Soundness of `evalDirectSupportBoundsBand`. -/
theorem evalDirectSupportBoundsBand_sound {m nLo nHi n R40 H0 : Nat} {up un : SInt}
    (h : evalDirectSupportBoundsBand m nLo nHi R40 H0 = some (up, un))
    (hlo : nLo ≤ n) (hhi : n ≤ nHi) :
    2 ≤ n ∧ 1 ≤ (R40 : ℝ) / 40 ∧
      (∀ H : ℝ, predecessorGaussianTerm n H ((R40 : ℝ) / 40) ≤ up.toReal) ∧
      (∀ H : ℝ, -predecessorGaussianTerm n H ((R40 : ℝ) / 40) ≤ un.toReal) := by
  unfold evalDirectSupportBoundsBand at h
  obtain ⟨hcond, h⟩ := guard_none_eq_some h
  rw [Bool.and_eq_true] at hcond
  have hnLo2 : 2 ≤ nLo := Nat.le_of_ble_eq_true hcond.1
  have hnLoHi : nLo ≤ nHi := Nat.le_of_ble_eq_true hcond.2
  cases hm0 : evalDirectSupportBoundsMesh m nLo R40 H0 with
  | none => rw [hm0] at h; cases h
  | some p0 =>
    rcases p0 with ⟨up0, un0⟩
    rw [hm0] at h
    obtain ⟨_, hR1, hup0, hun0⟩ := evalDirectSupportBoundsMesh_sound hm0
    obtain ⟨hP0, hN0, hrest⟩ := evalDirectSupportBoundsBandAux_sound (Nat.sub nHi nLo) nLo h
    refine ⟨by omega, hR1, ?_⟩
    rcases eq_or_lt_of_le hlo with rfl | hgt
    · exact ⟨fun H => (hup0 H).trans hP0, fun H => (hun0 H).trans hN0⟩
    · exact hrest n (by omega) (by change n ≤ nLo + (nHi - nLo); omega)

/-- Soundness of `lookupSupportBandTable` on a table passing `checkSupportBandTable`. -/
theorem lookupSupportBandTable_sound {m nLo nHi n H0 R40 : Nat}
    {tbl : List (Nat × SInt × SInt)} {up un : SInt}
    (htbl : checkSupportBandTable m nLo nHi H0 tbl = true)
    (hlook : lookupSupportBandTable tbl R40 = some (up, un))
    (hlo : nLo ≤ n) (hhi : n ≤ nHi) :
    2 ≤ n ∧ 1 ≤ (R40 : ℝ) / 40 ∧
      (∀ H : ℝ, predecessorGaussianTerm n H ((R40 : ℝ) / 40) ≤ up.toReal) ∧
      (∀ H : ℝ, -predecessorGaussianTerm n H ((R40 : ℝ) / 40) ≤ un.toReal) := by
  unfold checkSupportBandTable at htbl
  simp only [Bool.and_eq_true, List.all_eq_true] at htbl
  have hmem : ∀ (l : List (Nat × SInt × SInt)),
      lookupSupportBandTable l R40 = some (up, un) → (R40, up, un) ∈ l := by
    intro l
    induction l with
    | nil => intro hl; simp [lookupSupportBandTable] at hl
    | cons hd tl ih =>
      intro hl
      rcases hd with ⟨r, up', un'⟩
      unfold lookupSupportBandTable at hl
      cases hbeq : Nat.beq r R40
      · rw [hbeq] at hl
        exact List.mem_cons_of_mem _ (ih hl)
      · rw [hbeq] at hl
        simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hl
        have hr : r = R40 := Nat.eq_of_beq_eq_true hbeq
        rcases hl with ⟨rfl, rfl⟩
        subst hr
        exact List.mem_cons_self
  have hrow := htbl.2 (R40, up, un) (hmem tbl hlook)
  dsimp only at hrow
  have hrow2 := hrow.2
  cases hband : evalDirectSupportBoundsBand m nLo nHi R40 H0 with
  | none => rw [hband] at hrow2; cases hrow2
  | some pairB =>
    rcases pairB with ⟨upB, unB⟩
    rw [hband, Bool.and_eq_true] at hrow2
    obtain ⟨hn2, hR1, hupB, hunB⟩ := evalDirectSupportBoundsBand_sound hband hlo hhi
    have hup_le := (SInt.ble_iff_toReal_le _ _).mp hrow2.1
    have hun_le := (SInt.ble_iff_toReal_le _ _).mp hrow2.2
    exact ⟨hn2, hR1, fun H => (hupB H).trans hup_le, fun H => (hunB H).trans hun_le⟩

/-- Core polynomial-gate soundness of `checkSignedSupportRayDI`. -/
theorem checkSignedSupportRayDI_sound {c S e q : URat} {rI BI : DInterval}
    {R40 : Nat} {U : SInt} {rVal bVal : ℝ}
    (hchk : checkSignedSupportRayDI c rI S e q BI R40 U = true)
    (hr_mem : rI.mem rVal) (hb_mem : BI.mem bVal) :
    let R : ℝ := (R40 : ℝ) / 40
    c.valid = true ∧ S.valid = true ∧ e.valid = true ∧ q.valid = true ∧
      0 < c.toReal ∧ 0 < rVal ∧ 1 ≤ R ∧ (1 / 5 : ℝ) - 3 * c.toReal < 0 ∧
      directSupportPolyQ rVal bVal e.toReal R < 0 ∧
      directSupportPolyQ1 rVal bVal R < 0 ∧
      directSupportPolyQ2 rVal R < 0 ∧
      directSupportPolyL c.toReal rVal bVal e.toReal R < 0 ∧
      directSupportPolyL1 c.toReal rVal R < 0 ∧
      U.toReal + c.toReal * directSupportPolyQ rVal bVal e.toReal R +
        rVal * S.toReal * q.toReal < 0 := by
  dsimp only
  unfold checkSignedSupportRayDI at hchk
  simp only [Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨hc_pos_b, hSv⟩, hev⟩, hqv⟩, hR40_b⟩, hcurv_b⟩, hr_pg⟩,
    ⟨⟨⟨⟨⟨hQ_b, hQ1_b⟩, hQ2_b⟩, hL_b⟩, hL1_b⟩, htot_b⟩⟩
  have hcv : c.valid = true := URat.valid_of_pos hc_pos_b
  have hc_pos : 0 < c.toReal := c.toReal_pos_of_pos hc_pos_b
  have hr_pos : 0 < rVal := ((DInterval.posGuard_iff rI).mp hr_pg).trans_le hr_mem.1
  have hR_ge1 : 1 ≤ (R40 : ℝ) / 40 := by
    have h40 : (40 : ℝ) ≤ (R40 : ℝ) := by exact_mod_cast Nat.le_of_ble_eq_true hR40_b
    linarith
  have hcurv : (1 / 5 : ℝ) - 3 * c.toReal < 0 := by
    have hlt_nat : c.den < 15 * c.num := by
      have h0 : c.den + 1 ≤ 15 * c.num := Nat.le_of_ble_eq_true hcurv_b
      omega
    have hcd_pos : (0 : ℝ) < (c.den : ℝ) := c.den_pos_of_valid hcv
    have hlt_real : (c.den : ℝ) < 15 * (c.num : ℝ) := by exact_mod_cast hlt_nat
    unfold URat.toReal
    have : (1 / 5 : ℝ) < 3 * ((c.num : ℝ) / (c.den : ℝ)) := by
      rw [show (3 : ℝ) * ((c.num : ℝ) / (c.den : ℝ)) = (3 * (c.num : ℝ)) / (c.den : ℝ) by ring,
        div_lt_div_iff₀ (by norm_num) hcd_pos]
      linarith
    linarith
  set R : ℝ := (R40 : ℝ) / 40
  have hcI := DInterval.mem_ofURat hcv
  have hSI := DInterval.mem_ofURat hSv
  have heI := DInterval.mem_ofURat hev
  have hqI := DInterval.mem_ofURat hqv
  have hRI : (DInterval.ofURat ⟨R40, 40⟩).mem R := by
    simpa [URat.toReal, R] using DInterval.mem_ofURat (q := ⟨R40, 40⟩) rfl
  have h32I : (DInterval.ofURat ⟨3, 2⟩).mem (3 / 2 : ℝ) := by
    simpa [URat.toReal] using DInterval.mem_ofURat (q := ⟨3, 2⟩) (by decide)
  have h25I : (DInterval.ofURat ⟨2, 5⟩).mem (2 / 5 : ℝ) := by
    simpa [URat.toReal] using DInterval.mem_ofURat (q := ⟨2, 5⟩) (by decide)
  have h12I : (DInterval.ofURat ⟨1, 2⟩).mem (1 / 2 : ℝ) := by
    simpa [URat.toReal] using DInterval.mem_ofURat (q := ⟨1, 2⟩) (by decide)
  have hR2 := DInterval.mem_sq hRI
  have hR3 := DInterval.mem_pow hRI 3
  have hQR_mem :
      (DInterval.add
        (DInterval.add
          (DInterval.add (DInterval.neg (DInterval.pow (DInterval.ofURat ⟨R40, 40⟩) 3))
            (DInterval.mul (DInterval.mul (DInterval.ofURat ⟨3, 2⟩) rI)
              (DInterval.sq (DInterval.ofURat ⟨R40, 40⟩))))
          (DInterval.mulNat 3 (DInterval.mul BI (DInterval.ofURat ⟨R40, 40⟩))))
        (DInterval.mul rI (DInterval.ofURat e))).mem
        (directSupportPolyQ rVal bVal e.toReal R) := by
    have hm := DInterval.mem_add
      (DInterval.mem_add
        (DInterval.mem_add (DInterval.mem_neg hR3) (DInterval.mem_mul (DInterval.mem_mul h32I hr_mem) hR2))
        (DInterval.mem_mulNat 3 (DInterval.mem_mul hb_mem hRI)))
      (DInterval.mem_mul hr_mem heI)
    have heq : -(R ^ 3) + (3 / 2 : ℝ) * rVal * R ^ 2 + ((3 : Nat) : ℝ) * (bVal * R) +
        rVal * e.toReal = directSupportPolyQ rVal bVal e.toReal R := by
      unfold directSupportPolyQ; push_cast; ring
    rwa [heq] at hm
  have hQ1R_mem :
      (DInterval.add
        (DInterval.add (DInterval.neg (DInterval.mulNat 3 (DInterval.sq (DInterval.ofURat ⟨R40, 40⟩))))
          (DInterval.mulNat 3 (DInterval.mul rI (DInterval.ofURat ⟨R40, 40⟩))))
        (DInterval.mulNat 3 BI)).mem
        (directSupportPolyQ1 rVal bVal R) := by
    have hm := DInterval.mem_add
      (DInterval.mem_add (DInterval.mem_neg (DInterval.mem_mulNat 3 hR2))
        (DInterval.mem_mulNat 3 (DInterval.mem_mul hr_mem hRI)))
      (DInterval.mem_mulNat 3 hb_mem)
    have heq : -(((3 : Nat) : ℝ) * R ^ 2) + ((3 : Nat) : ℝ) * (rVal * R) + ((3 : Nat) : ℝ) * bVal =
        directSupportPolyQ1 rVal bVal R := by
      unfold directSupportPolyQ1; push_cast; ring
    rwa [heq] at hm
  have hQ2R_mem :
      (DInterval.add (DInterval.neg (DInterval.mulNat 6 (DInterval.ofURat ⟨R40, 40⟩)))
        (DInterval.mulNat 3 rI)).mem
        (directSupportPolyQ2 rVal R) := by
    have hm := DInterval.mem_add (DInterval.mem_neg (DInterval.mem_mulNat 6 hRI))
      (DInterval.mem_mulNat 3 hr_mem)
    have heq : -(((6 : Nat) : ℝ) * R) + ((3 : Nat) : ℝ) * rVal = directSupportPolyQ2 rVal R := by
      unfold directSupportPolyQ2; push_cast; ring
    rwa [heq] at hm
  have hLR_mem :
      (DInterval.add
        (DInterval.mul (DInterval.ofURat ⟨2, 5⟩)
          (DInterval.add (DInterval.add (DInterval.divNat (DInterval.sq (DInterval.ofURat ⟨R40, 40⟩)) 2)
            (DInterval.ofURat ⟨1, 2⟩)) (DInterval.ofURat e)))
        (DInterval.mul (DInterval.ofURat c)
          (DInterval.add
            (DInterval.add (DInterval.neg (DInterval.mulNat 3 (DInterval.sq (DInterval.ofURat ⟨R40, 40⟩))))
              (DInterval.mulNat 3 (DInterval.mul rI (DInterval.ofURat ⟨R40, 40⟩))))
            (DInterval.mulNat 3 BI)))).mem
        (directSupportPolyL c.toReal rVal bVal e.toReal R) := by
    have hm := DInterval.mem_add
      (DInterval.mem_mul h25I
        (DInterval.mem_add (DInterval.mem_add (DInterval.mem_divNat hR2 (by decide : 1 ≤ 2)) h12I) heI))
      (DInterval.mem_mul hcI hQ1R_mem)
    unfold directSupportPolyL; push_cast at hm ⊢; exact hm
  have hL1R_mem := DInterval.mem_add (DInterval.mem_mul h25I hRI) (DInterval.mem_mul hcI hQ2R_mem)
  have htot_mem := DInterval.mem_add
    (DInterval.mem_add (ptFA_mem U) (DInterval.mem_mul hcI hQR_mem))
    (DInterval.mem_mul (DInterval.mem_mul hr_mem hSI) hqI)
  refine ⟨hcv, hSv, hev, hqv, hc_pos, hr_pos, hR_ge1, hcurv,
    hQR_mem.2.trans_lt (sint_blt_neg hQ_b),
    hQ1R_mem.2.trans_lt (sint_blt_neg hQ1_b),
    hQ2R_mem.2.trans_lt (sint_blt_neg hQ2_b),
    hLR_mem.2.trans_lt (sint_blt_neg hL_b),
    hL1R_mem.2.trans_lt (sint_blt_neg hL1_b),
    htot_mem.2.trans_lt (sint_blt_neg htot_b)⟩

/-- Positive-ray exclusion (`y < R40 / 40` on `support P`) from `checkSignedSupportRayPosWithTable`. -/
theorem checkSignedSupportRayPosWithTable_sound
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {m nLo nHi n H0 R40 : Nat} {tbl : List (Nat × SInt × SInt)}
    {c S e q : URat} {rI BposI : DInterval} {rVal bPosVal A H : ℝ}
    (htbl : checkSupportBandTable m nLo nHi H0 tbl = true)
    (hscale : checkScaleBoundsBandNat nLo nHi S e = true)
    (hray : checkSignedSupportRayPosWithTable tbl c rI S e q BposI R40 = true)
    (hlo : nLo ≤ n) (hhi : n ≤ nHi)
    (hA : optimalConstant (n - 1) ≤ A)
    (hmax : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n)
    (hc_le : c.toReal ≤ optimalConstant n)
    (hq_ge : (n : ℝ) * max 0 (A - optimalConstant n) ≤ q.toReal)
    (hr_mem : rI.mem rVal) (hb_mem : BposI.mem bPosVal)
    (hρ : thirdAbsoluteMoment P ≤ rVal)
    (hβ : signedSecondMoment P ≤ bPosVal)
    {y : ℝ} (hy : y ∈ (P : Measure ℝ).support) :
    y < (R40 : ℝ) / 40 := by
  unfold checkSignedSupportRayPosWithTable at hray
  cases hlook : lookupSupportBandTable tbl R40 with
  | none => rw [hlook] at hray; cases hray
  | some pairU =>
    rcases pairU with ⟨up, un⟩
    rw [hlook] at hray
    obtain ⟨hn2, hR1, hup, _⟩ := lookupSupportBandTable_sound htbl hlook hlo hhi
    obtain ⟨_, _, _, hS_le, he_le⟩ := checkScaleBoundsBandNat_sound hscale hlo hhi
    obtain ⟨_, _, _, _, hc_pos, _, _, hcurv, hQ, hQ1, hQ2, hL, hL1, htot⟩ :=
      checkSignedSupportRayDI_sound hray hr_mem hb_mem
    by_contra hge
    exact direct_gaussian_support_exclusion_pos hP hn2 hA hmax hc_pos hc_le hρ hβ
      hS_le he_le q.toReal_nonneg hq_ge hR1 hQ hQ1 hQ2 hL hL1 hcurv hup htot
      (le_of_not_gt hge) hy

/-- Negative-ray exclusion (`-(R40 / 40) < y` on `support P`) from `checkSignedSupportRayNegWithTable`. -/
theorem checkSignedSupportRayNegWithTable_sound
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {m nLo nHi n H0 R40 : Nat} {tbl : List (Nat × SInt × SInt)}
    {c S e q : URat} {rI BnegI : DInterval} {rVal bNegVal A H : ℝ}
    (htbl : checkSupportBandTable m nLo nHi H0 tbl = true)
    (hscale : checkScaleBoundsBandNat nLo nHi S e = true)
    (hray : checkSignedSupportRayNegWithTable tbl c rI S e q BnegI R40 = true)
    (hlo : nLo ≤ n) (hhi : n ≤ nHi)
    (hA : optimalConstant (n - 1) ≤ A)
    (hmax : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n)
    (hc_le : c.toReal ≤ optimalConstant n)
    (hq_ge : (n : ℝ) * max 0 (A - optimalConstant n) ≤ q.toReal)
    (hr_mem : rI.mem rVal) (hb_mem : BnegI.mem bNegVal)
    (hρ : thirdAbsoluteMoment P ≤ rVal)
    (hβ : -signedSecondMoment P ≤ bNegVal)
    {y : ℝ} (hy : y ∈ (P : Measure ℝ).support) :
    -((R40 : ℝ) / 40) < y := by
  unfold checkSignedSupportRayNegWithTable at hray
  cases hlook : lookupSupportBandTable tbl R40 with
  | none => rw [hlook] at hray; cases hray
  | some pairU =>
    rcases pairU with ⟨up, un⟩
    rw [hlook] at hray
    obtain ⟨hn2, hR1, _, hun⟩ := lookupSupportBandTable_sound htbl hlook hlo hhi
    obtain ⟨_, _, _, hS_le, he_le⟩ := checkScaleBoundsBandNat_sound hscale hlo hhi
    obtain ⟨_, _, _, _, hc_pos, _, _, hcurv, hQ, hQ1, hQ2, hL, hL1, htot⟩ :=
      checkSignedSupportRayDI_sound hray hr_mem hb_mem
    by_contra hle
    have hge : (R40 : ℝ) / 40 ≤ -y := by linarith [le_of_not_gt hle]
    have hsupp_neg : -(-y) ∈ (P : Measure ℝ).support := by simpa using hy
    exact direct_gaussian_support_exclusion_neg hP hn2 hA hmax hc_pos hc_le hρ hβ
      hS_le he_le q.toReal_nonneg hq_ge hR1 hQ hQ1 hQ2 hL hL1 hcurv hun htot hge hsupp_neg

/-! ## 2. General-`N` `DInterval` Fourier Evaluator Soundness -/

private theorem sumInvCubeLoopDI_sound :
    ∀ (rem cur : Nat) (acc : DInterval) {accVal : ℝ},
      1 ≤ cur → acc.mem accVal →
      (sumInvCubeLoopDI cur rem acc).mem
        (accVal + ∑ j ∈ Finset.Ico cur (cur + rem), ((j : ℝ) ^ 3)⁻¹)
  | 0, cur, acc, accVal, _, hacc => by
      simp [sumInvCubeLoopDI]
      exact hacc
  | rem' + 1, cur, acc, accVal, hcur, hacc => by
      unfold sumInvCubeLoopDI
      have hj3_pos : 1 ≤ Nat.mul cur (Nat.mul cur cur) := by
        change 1 ≤ cur * (cur * cur)
        exact Nat.mul_pos hcur (Nat.mul_pos hcur hcur)
      have hj3_pg : (DInterval.ofNat (Nat.mul cur (Nat.mul cur cur))).posGuard = true :=
        posGuard_ofNat_ge1 hj3_pos
      have hj3_mem : (DInterval.ofNat (Nat.mul cur (Nat.mul cur cur))).mem ((cur : ℝ) ^ 3) := by
        have hm := DInterval.mem_ofNat (Nat.mul cur (Nat.mul cur cur))
        have heq : ((Nat.mul cur (Nat.mul cur cur) : ℕ) : ℝ) = (cur : ℝ) ^ 3 := by
          change ((cur * (cur * cur) : ℕ) : ℝ) = _; push_cast; ring
        rwa [heq] at hm
      have hinv := DInterval.mem_invPos hj3_pg hj3_mem
      have hstep := sumInvCubeLoopDI_sound rem' (Nat.add cur 1)
        (DInterval.add acc (DInterval.invPos (DInterval.ofNat (Nat.mul cur (Nat.mul cur cur)))))
        (by change 1 ≤ cur + 1; omega) (DInterval.mem_add hacc hinv)
      have hico : Finset.Ico cur (cur + (rem' + 1)) =
          insert cur (Finset.Ico (cur + 1) (cur + 1 + rem')) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hico, Finset.sum_insert (by simp)]
      have hadd_eq : Nat.add cur 1 = cur + 1 := rfl
      rw [hadd_eq] at hstep
      simpa [add_assoc] using hstep

/-- Soundness of `evalS3DI`: encloses `highSeriesS3`. -/
theorem evalS3DI_sound : evalS3DI.mem highSeriesS3 := by
  unfold evalS3DI highSeriesS3
  have hloop := sumInvCubeLoopDI_sound 20 1 DInterval.zero (by decide) DInterval.mem_zero
  have h800 : (DInterval.ofURat ⟨1, 800⟩).mem (1 / 800 : ℝ) := by
    simpa [URat.toReal] using DInterval.mem_ofURat (q := ⟨1, 800⟩) (by decide)
  have hico : Finset.Ico (1 : ℕ) (1 + 20) = Finset.Icc 1 20 := rfl
  rw [zero_add, hico] at hloop
  exact DInterval.mem_add hloop h800

private theorem sumInvSubPow5LoopDI_sound :
    ∀ (rem cur : Nat) {wI acc out : DInterval} {w accVal : ℝ},
      1 ≤ cur → wI.mem w → acc.mem accVal →
      sumInvSubPow5LoopDI cur rem wI acc = some out →
      out.mem (accVal + ∑ j ∈ Finset.Ico cur (cur + rem), (((j : ℝ) - w) ^ 5)⁻¹)
  | 0, cur, wI, acc, out, w, accVal, _, _, hacc, h => by
      simp only [sumInvSubPow5LoopDI, Option.some.injEq] at h
      subst h; simpa using hacc
  | rem' + 1, cur, wI, acc, out, w, accVal, hcur, hw, hacc, h => by
      unfold sumInvSubPow5LoopDI at h
      obtain ⟨hp5_pg, h⟩ := guard_none_eq_some h
      have hdiff_mem := DInterval.mem_sub (DInterval.mem_ofNat cur) hw
      have hp5_mem := DInterval.mem_pow hdiff_mem 5
      have hinv := DInterval.mem_invPos hp5_pg hp5_mem
      have hstep := sumInvSubPow5LoopDI_sound rem' (Nat.add cur 1)
        (by change 1 ≤ cur + 1; omega) hw (DInterval.mem_add hacc hinv) h
      have hico : Finset.Ico cur (cur + (rem' + 1)) =
          insert cur (Finset.Ico (cur + 1) (cur + 1 + rem')) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hico, Finset.sum_insert (by simp)]
      have hadd_eq : Nat.add cur 1 = cur + 1 := rfl
      rw [hadd_eq] at hstep
      simpa [add_assoc] using hstep

/-- Soundness of `evalS5DI`: encloses `highSeriesS5 w.toReal`. -/
theorem evalS5DI_sound {w : URat} {s5I : DInterval}
    (h : evalS5DI w = some s5I) :
    0 < w.toReal ∧ w.toReal ≤ 1 / 4 ∧ s5I.mem (highSeriesS5 w.toReal) := by
  unfold evalS5DI at h
  obtain ⟨hg, h⟩ := guard_none_eq_some h
  rw [Bool.and_eq_true] at hg
  have hw_val := URat.valid_of_pos hg.1
  have hw_pos : 0 < w.toReal := w.toReal_pos_of_pos hg.1
  have hw_le : w.toReal ≤ 1 / 4 := by
    have hnat := Nat.le_of_ble_eq_true hg.2
    have hreal : 4 * (w.num : ℝ) ≤ (w.den : ℝ) := by
      have h0 : ((Nat.mul 4 w.num : ℕ) : ℝ) ≤ (w.den : ℝ) := by exact_mod_cast hnat
      simpa [Nat.mul_eq] using h0
    unfold URat.toReal
    rw [div_le_div_iff₀ (w.den_pos_of_valid hw_val) (by norm_num)]
    linarith
  have hwI := DInterval.mem_ofURat hw_val
  dsimp only at h
  cases hs20 : sumInvSubPow5LoopDI 1 20 (DInterval.ofURat w) DInterval.zero with
  | none => rw [hs20] at h; cases h
  | some s20 =>
    rw [hs20] at h
    obtain ⟨hp4_pg, h⟩ := guard_none_eq_some h
    injection h with hEq
    subst hEq
    have hloop := sumInvSubPow5LoopDI_sound 20 1 (by decide) hwI DInterval.mem_zero hs20
    have hico : Finset.Ico (1 : ℕ) (1 + 20) = Finset.Icc 1 20 := rfl
    rw [zero_add, hico] at hloop
    have hp4_mem := DInterval.mem_pow (DInterval.mem_sub (DInterval.mem_ofNat 20) hwI) 4
    have htail := DInterval.mem_divNat (DInterval.mem_invPos hp4_pg hp4_mem) (by decide : 1 ≤ 4)
    push_cast at hp4_mem htail
    rw [one_div] at htail
    exact ⟨hw_pos, hw_le, DInterval.mem_add hloop htail⟩

theorem highTailRationalL_anti {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    highTailRationalL b ≤ highTailRationalL a := by
  unfold highTailRationalL
  have hb : 0 ≤ b := ha.trans hab
  have hd1 : 0 < b ^ 2 + 4 * b + 2 := by positivity
  have hd2 : 0 < a ^ 2 + 4 * a + 2 := by positivity
  rw [div_le_div_iff₀ hd1 hd2]
  have hdiff : (a + 2) * (b ^ 2 + 4 * b + 2) - (b + 2) * (a ^ 2 + 4 * a + 2) =
      (b - a) * (b * a + 2 * b + 2 * a + 6) := by ring
  have hpos_fac : 0 ≤ (b - a) * (b * a + 2 * b + 2 * a + 6) :=
    mul_nonneg (sub_nonneg.mpr hab) (by positivity)
  linarith only [hdiff, hpos_fac]

/-- Antitonicity of `highTailRationalL x = (x + 2) / (x^2 + 4x + 2)` on `[0, ∞)`, so
`ratTailDI xI` upper-bounds `highTailRationalL x` for every `x` enclosed by `xI`. -/
theorem ratTailDI_sound {xI rtI : DInterval} {x : ℝ}
    (hx : xI.mem x) (h : ratTailDI xI = some rtI) :
    0 ≤ x ∧ 0 ≤ highTailRationalL x ∧ highTailRationalL x ≤ rtI.hi.toReal ∧
      0 ≤ highTailRationalL xI.lo.toReal ∧
      highTailRationalL x ≤ highTailRationalL xI.lo.toReal ∧
      rtI.mem (highTailRationalL xI.lo.toReal) := by
  unfold ratTailDI at h
  obtain ⟨hnn_g, h⟩ := guard_none_eq_some h
  obtain ⟨hden_pg, h⟩ := guard_none_eq_some h
  injection h with hEq; subst hEq
  have hx0_lo : 0 ≤ xI.lo.toReal := (DInterval.nonnegGuard_iff xI).mp hnn_g
  have hx0 : 0 ≤ x := hx0_lo.trans hx.1
  have hrt_nn : 0 ≤ highTailRationalL x := (highTailRationalL_pos hx0).le
  have hxl := ptFA_mem xI.lo
  have h2 := DInterval.mem_ofNat 2
  have hnum := DInterval.mem_add hxl h2
  have hden := DInterval.mem_add (DInterval.mem_add (DInterval.mem_sq hxl) (DInterval.mem_mulNat 4 hxl)) h2
  have hdiv := DInterval.mem_divPos hden_pg hnum hden
  push_cast at hdiv
  have hanti : highTailRationalL x ≤ highTailRationalL xI.lo.toReal :=
    highTailRationalL_anti hx0_lo hx.1
  exact ⟨hx0, hrt_nn, hanti.trans hdiv.2, (highTailRationalL_pos hx0_lo).le, hanti, hdiv⟩

set_option maxHeartbeats 800000 in
/-- Soundness of `highPriceOneDI`: bounds `highRefinedSum` (always when `requireRefined = true`,
producing all six floor-`N` refined guards) or `highBasicSum` (when `requireRefined = false` and
`1/4 > N κ b^2`, producing the four floor-`N` basic guards). -/
theorem highPriceOneDI_sound {requireRefined : Bool} {N : Nat}
    {MI aI dI mI : DInterval} {w : URat} {out : SInt}
    {M α d M_E : ℝ}
    (hM : MI.mem M) (ha : aI.mem α) (hd : dI.mem d) (hm : mI.mem M_E)
    (h : highPriceOneDI requireRefined N MI aI dI w mI = some out) :
    let r := w.toReal
    5 ≤ N ∧ 1 ≤ M ∧ 0 < α ∧ 0 < d ∧ 0 ≤ M_E ∧ 0 < r ∧ r ≤ 1 / 4 ∧
      1 ≤ 2 * (N : ℝ) * highCStar M ∧
      1 ≤ 2 * (N : ℝ) * (α * highCoreSineSlope r ^ 2 * r ^ 2) ∧
      1 ≤ 2 * (N : ℝ) * (α * (23 / 48 : ℝ) ^ 2) ∧
      1 ≤ 2 * (N : ℝ) * (1 / 8 : ℝ) ∧
      (0 < highChordSlope M → 1 ≤ 2 * (N : ℝ) * highChordCq M) ∧
      ((1 / 4 : ℝ) ≤ (N : ℝ) * highHalfPeriodKappa α d * highCutoffB ^ 2 ∧
         0 ≤ out.toReal ∧ highRefinedSum M α d r M_E (N : ℝ) ≤ out.toReal ∨
       requireRefined = false ∧
         0 ≤ out.toReal ∧ highBasicSum M α d r M_E (N : ℝ) ≤ out.toReal) := by
  dsimp only
  unfold highPriceOneDI at h
  obtain ⟨hg0, h⟩ := guard_none_eq_some h
  simp only [Bool.and_eq_true] at hg0
  rcases hg0 with ⟨⟨⟨⟨⟨⟨⟨hN5_b, ha_pg⟩, hd_pg⟩, hm_nng⟩, hM1_b⟩, hM_lohi⟩, hw_pos_b⟩, hw4_b⟩
  have hN5 : 5 ≤ N := Nat.le_of_ble_eq_true hN5_b
  have hNR_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have ha_pos : 0 < α := ((DInterval.posGuard_iff aI).mp ha_pg).trans_le ha.1
  have hd_pos : 0 < d := ((DInterval.posGuard_iff dI).mp hd_pg).trans_le hd.1
  have hm_nn : 0 ≤ M_E := ((DInterval.nonnegGuard_iff mI).mp hm_nng).trans hm.1
  have hM1 : 1 ≤ M := by
    have hble := (SInt.ble_iff_toReal_le _ _).mp hM1_b
    rw [DInterval.toReal_ofNat_lo, Nat.cast_one] at hble
    exact hble.trans hM.1
  obtain ⟨hh_pg, h⟩ := guard_none_eq_some h
  obtain ⟨hguards_b, h⟩ := guard_none_eq_some h
  simp only [Bool.and_eq_true] at hguards_b
  rcases hguards_b with ⟨⟨hg1_b, hg3_b⟩, hg5_b⟩
  obtain ⟨href_req_b, h⟩ := guard_true_none_eq_someG h
  cases hsqN : DInterval.sqrtCheckedPos (DInterval.ofNat N) with
  | none => rw [hsqN] at h; cases h
  | some sqrtNI =>
  cases hsqA : DInterval.sqrtCheckedPos aI with
  | none => rw [hsqN, hsqA] at h; cases h
  | some sqrtAI =>
  cases hs5 : evalS5DI w with
  | none => rw [hsqN, hsqA, hs5] at h; cases h
  | some s5I =>
    rw [hsqN, hsqA, hs5] at h
    obtain ⟨hr_pos, hr_le14, hs5_mem⟩ := evalS5DI_sound hs5
    have hw_val := URat.valid_of_pos hw_pos_b
    set r := w.toReal
    set oneI := DInterval.ofNat 1
    set pI := DInterval.ofURat ⟨333, 106⟩
    set spI := DInterval.ofURat ⟨4431, 2500⟩
    set b2I := DInterval.ofURat ⟨81, 100⟩
    set b4I := DInterval.ofURat ⟨6561, 10000⟩
    set w2UR : URat := ⟨Nat.mul w.num w.num, Nat.mul w.den w.den⟩
    set w2I := DInterval.ofURat w2UR
    set hI := DInterval.sub pI (DInterval.mul (DInterval.ofURat ⟨5324, 1029⟩) w2I)
    have hpI : pI.mem (333 / 106 : ℝ) := by
      simpa [URat.toReal] using DInterval.mem_ofURat (q := ⟨333, 106⟩) (by decide)
    have hspI : spI.mem (4431 / 2500 : ℝ) := by
      simpa [URat.toReal] using DInterval.mem_ofURat (q := ⟨4431, 2500⟩) (by decide)
    have hb2I : b2I.mem ((9 / 10 : ℝ) ^ 2) := by
      have hm0 := DInterval.mem_ofURat (q := ⟨81, 100⟩) (by decide)
      simpa [URat.toReal, show (81 : ℝ) / 100 = (9 / 10 : ℝ) ^ 2 by norm_num] using hm0
    have hb4I : b4I.mem ((9 / 10 : ℝ) ^ 4) := by
      have hm0 := DInterval.mem_ofURat (q := ⟨6561, 10000⟩) (by decide)
      simpa [URat.toReal, show (6561 : ℝ) / 10000 = (9 / 10 : ℝ) ^ 4 by norm_num] using hm0
    have hw2_val : w2UR.valid = true := by
      dsimp [w2UR, URat.valid]
      have hd0 : 1 ≤ w.den := Nat.pos_of_ne_zero (by
        have := w.den_pos_of_valid hw_val; exact_mod_cast this.ne')
      exact Nat.ble_eq_true_of_le (Nat.mul_pos hd0 hd0)
    have hw2I : w2I.mem (r ^ 2) := by
      have hm0 := DInterval.mem_ofURat hw2_val
      have heq : w2UR.toReal = r ^ 2 := by
        dsimp [w2UR, r]; unfold URat.toReal
        change ((w.num * w.num : ℕ) : ℝ) / ((w.den * w.den : ℕ) : ℝ) = _; push_cast; ring
      rwa [heq] at hm0
    have hhI : hI.mem (highCoreSineSlope r) := by
      have h5324 : (DInterval.ofURat ⟨5324, 1029⟩).mem ((22 / 7 : ℝ) ^ 3 / 6) := by
        have hm0 := DInterval.mem_ofURat (q := ⟨5324, 1029⟩) (by decide)
        simpa [URat.toReal, show (5324 : ℝ) / 1029 = (22 / 7 : ℝ) ^ 3 / 6 by norm_num] using hm0
      have hm_sub := DInterval.mem_sub hpI (DInterval.mem_mul h5324 hw2I)
      have heq : (333 / 106 : ℝ) - ((22 / 7 : ℝ) ^ 3 / 6) * r ^ 2 = highCoreSineSlope r := by
        unfold highCoreSineSlope; ring
      rwa [heq] at hm_sub
    have hh_lo_pos : 0 < hI.lo.toReal := (DInterval.posGuard_iff hI).mp hh_pg
    have hh_pos : 0 < highCoreSineSlope r := hh_lo_pos.trans_le hhI.1
    set Mp3 := DInterval.add MI (DInterval.ofNat 3)
    set cQtrI := DInterval.sub (DInterval.ofURat ⟨1, 8⟩) (DInterval.divNat Mp3 384)
    set cBI := DInterval.sub (DInterval.ofURat ⟨81, 200⟩) (DInterval.divNat (DInterval.mul Mp3 b4I) 24)
    set cStarLo := SInt.min cQtrI.lo cBI.lo
    have hMp3 : Mp3.mem (M + 3) := by simpa using DInterval.mem_add hM (DInterval.mem_ofNat 3)
    have hcQtr_mem : cQtrI.mem (highChordCq M) := by
      have h18 : (DInterval.ofURat ⟨1, 8⟩).mem (1 / 8 : ℝ) := by
        simpa [URat.toReal] using DInterval.mem_ofURat (q := ⟨1, 8⟩) (by decide)
      have hm_sub := DInterval.mem_sub h18 (DInterval.mem_divNat hMp3 (by decide : 1 ≤ 384))
      unfold highChordCq; push_cast at hm_sub ⊢; exact hm_sub
    have hcStar_ge : cStarLo.toReal ≤ highCStar M := by
      dsimp [cStarLo]; rw [SInt.toReal_min]
      have h81 : (DInterval.ofURat ⟨81, 200⟩).mem (81 / 200 : ℝ) := by
        simpa [URat.toReal] using DInterval.mem_ofURat (q := ⟨81, 200⟩) (by decide)
      have hcB_mem := DInterval.mem_sub h81
        (DInterval.mem_divNat (DInterval.mem_mul hMp3 hb4I) (by decide : 1 ≤ 24))
      push_cast at hcB_mem
      unfold highCStar highQuadC
      refine min_le_min ?_ ?_
      · linarith only [hcQtr_mem.1, show (1 / 4 : ℝ) / 2 - (M + 3) * (1 / 4 : ℝ) ^ 2 / 24 =
          highChordCq M by unfold highChordCq; ring]
      · linarith only [hcB_mem.1, show (81 / 100 : ℝ) / 2 - (M + 3) * (81 / 100 : ℝ) ^ 2 / 24 =
          (81 / 200 : ℝ) - (M + 3) * (9 / 10 : ℝ) ^ 4 / 24 by norm_num]
    set a2348I := DInterval.mul aI (DInterval.ofURat ⟨529, 2304⟩)
    set kapI := DInterval.mul a2348I (DInterval.sq dI)
    set xKap := DInterval.mulNat N (DInterval.mul kapI b2I)
    have hahw2_mem : (DInterval.mul aI (DInterval.mul (DInterval.sq hI) w2I)).mem
        (α * (highCoreSineSlope r ^ 2 * r ^ 2)) :=
      DInterval.mem_mul ha (DInterval.mem_mul (DInterval.mem_sq hhI) hw2I)
    have h529 : (DInterval.ofURat ⟨529, 2304⟩).mem ((23 / 48 : ℝ) ^ 2) := by
      have hm0 := DInterval.mem_ofURat (q := ⟨529, 2304⟩) (by decide)
      simpa [URat.toReal, show (529 : ℝ) / 2304 = (23 / 48 : ℝ) ^ 2 by norm_num] using hm0
    have ha2348_mem : a2348I.mem (α * (23 / 48 : ℝ) ^ 2) := DInterval.mem_mul ha h529
    have hkap_mem : kapI.mem (highHalfPeriodKappa α d) := by
      unfold highHalfPeriodKappa
      simpa [mul_assoc] using DInterval.mem_mul ha2348_mem (DInterval.mem_sq hd)
    have hxKap_mem : xKap.mem ((N : ℝ) * highHalfPeriodKappa α d * highCutoffB ^ 2) := by
      unfold highCutoffB
      have hm0 := DInterval.mem_mulNat N (DInterval.mem_mul hkap_mem hb2I)
      simpa [mul_assoc] using hm0
    have hg1 : 1 ≤ 2 * (N : ℝ) * highCStar M := by
      have hle := (SInt.ble_iff_toReal_le _ _).mp hg1_b
      have hm0 := (DInterval.mem_mulNat (Nat.mul 2 N) (ptFA_mem cStarLo)).1
      have hmul : ((Nat.mul 2 N : ℕ) : ℝ) * cStarLo.toReal ≤ 2 * (N : ℝ) * highCStar M := by
        rw [show ((Nat.mul 2 N : ℕ) : ℝ) = 2 * (N : ℝ) by simp [Nat.mul_eq]]
        exact mul_le_mul_of_nonneg_left hcStar_ge (by positivity)
      linarith only [mem_one_natG.2, hle, hm0, hmul]
    have hg3 : 1 ≤ 2 * (N : ℝ) * (α * highCoreSineSlope r ^ 2 * r ^ 2) := by
      have hle := (SInt.ble_iff_toReal_le _ _).mp hg3_b
      have hm0 := (DInterval.mem_mulNat (Nat.mul 2 N)
        (ptFA_mem (DInterval.mul aI (DInterval.mul (DInterval.sq hI) w2I)).lo)).1
      have hmul : ((Nat.mul 2 N : ℕ) : ℝ) *
          (DInterval.mul aI (DInterval.mul (DInterval.sq hI) w2I)).lo.toReal ≤
          2 * (N : ℝ) * (α * highCoreSineSlope r ^ 2 * r ^ 2) := by
        rw [show ((Nat.mul 2 N : ℕ) : ℝ) = 2 * (N : ℝ) by simp [Nat.mul_eq],
          show α * highCoreSineSlope r ^ 2 * r ^ 2 = α * (highCoreSineSlope r ^ 2 * r ^ 2) by ring]
        exact mul_le_mul_of_nonneg_left hahw2_mem.1 (by positivity)
      linarith only [mem_one_natG.2, hle, hm0, hmul]
    have hg5 : 1 ≤ 2 * (N : ℝ) * (α * (23 / 48 : ℝ) ^ 2) := by
      have hle := (SInt.ble_iff_toReal_le _ _).mp hg5_b
      have hm0 := (DInterval.mem_mulNat (Nat.mul 2 N) (ptFA_mem a2348I.lo)).1
      have hmul : ((Nat.mul 2 N : ℕ) : ℝ) * a2348I.lo.toReal ≤
          2 * (N : ℝ) * (α * (23 / 48 : ℝ) ^ 2) := by
        rw [show ((Nat.mul 2 N : ℕ) : ℝ) = 2 * (N : ℝ) by simp [Nat.mul_eq]]
        exact mul_le_mul_of_nonneg_left ha2348_mem.1 (by positivity)
      linarith only [mem_one_natG.2, hle, hm0, hmul]
    have hg6 : 1 ≤ 2 * (N : ℝ) * (1 / 8 : ℝ) := by
      have : (5 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN5
      linarith
    have hg1_opt : 0 < highChordSlope M → 1 ≤ 2 * (N : ℝ) * highChordCq M := by
      intro _
      have hcs_le : highCStar M ≤ highChordCq M := by
        unfold highCStar highChordCq highQuadC
        exact (min_le_left _ _).trans_eq (by ring)
      exact hg1.trans (mul_le_mul_of_nonneg_left hcs_le (by positivity))
    -- Unpack exponential and arithmetic enclosures:
    cases heCstar : expNegNonnegChecked (DInterval.mulNat N (ptFA cStarLo)) with
    | none => rw [heCstar] at h; cases h
    | some eCstar =>
      rw [heCstar] at h
      dsimp -zetaDelta only at h
      obtain ⟨hpos3_b, h⟩ := guard_none_eq_some h
      simp only [Bool.and_eq_true] at hpos3_b
      rcases hpos3_b with ⟨⟨hnah2_pg, hden2_pg⟩, hden4_pg⟩
      cases heWing : expNegNonnegChecked
          (DInterval.mulNat N (ptFA (DInterval.mul aI (DInterval.mul (DInterval.sq hI) w2I)).lo)) with
      | none => rw [heWing] at h; cases h
      | some eWing =>
      cases heKap : expNegNonnegChecked (ptFA xKap.lo) with
      | none => rw [heWing, heKap] at h; cases h
      | some eKap =>
      cases he5 : expNegNonnegChecked (DInterval.mulNat N (ptFA a2348I.lo)) with
      | none => rw [heWing, heKap, he5] at h; cases h
      | some e5 =>
      cases heComp : expNegNonnegChecked (DInterval.ofURat ⟨N, 8⟩) with
      | none => rw [heWing, heKap, he5, heComp] at h; cases h
      | some eComp =>
      cases hrtComp : ratTailDI (DInterval.ofURat ⟨N, 8⟩) with
      | none => rw [heWing, heKap, he5, heComp, hrtComp] at h; cases h
      | some rtComp =>
      cases hsqM1 : DInterval.sqrtChecked (DInterval.sub (ptFA MI.hi) oneI) with
      | none => rw [heWing, heKap, he5, heComp, hrtComp, hsqM1] at h; cases h
      | some sqMm1 =>
        rw [heWing, heKap, he5, heComp, hrtComp, hsqM1] at h
        injection h with hOutEq
        obtain ⟨hsqN_mem, hsqN_pg, _⟩ := DInterval.mem_sqrtCheckedPos hsqN (DInterval.mem_ofNat N)
        obtain ⟨hsqA_mem, hsqA_pg, _⟩ := DInterval.mem_sqrtCheckedPos hsqA ha
        have hsqN_lo_pos : 0 < sqrtNI.lo.toReal := (DInterval.posGuard_iff sqrtNI).mp hsqN_pg
        have hsqA_lo_pos : 0 < sqrtAI.lo.toReal := (DInterval.posGuard_iff sqrtAI).mp hsqA_pg
        have hpi32 : (333 / 106 : ℝ) * (4431 / 2500 : ℝ) ≤ Real.pi ^ ((3 : ℝ) / 2) := by
          rw [pi_rpow_three_halves]
          exact mul_le_mul certConstPi_lower.le certFourierConstSqrtPi_lower.le
            (by norm_num) Real.pi_pos.le
        have hpi2 : (333 / 106 : ℝ) ^ 2 ≤ Real.pi ^ 2 :=
          pow_le_pow_left₀ (by norm_num) certConstPi_lower.le 2
        -- Bound Term 1 (`firstBase` and optional `highTerm1Opt`):
        have heCstar_mem := mem_expNegNonnegChecked heCstar
          (DInterval.mem_mulNat N (ptFA_mem cStarLo))
        have ht1_base : highTerm1 M (N : ℝ) ≤
            (DInterval.mulNat 2 (DInterval.mul (ptFA sqrtNI.hi) eCstar)).hi.toReal := by
          unfold highTerm1
          rw [neg_mul]
          have hexp_le : Real.exp (-((N : ℝ) * highCStar M)) ≤ Real.exp (-((N : ℝ) * cStarLo.toReal)) :=
            Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hcStar_ge hNR_pos.le))
          have hmul := mul_le_mul hsqN_mem.2 hexp_le (Real.exp_pos _).le
            ((Real.sqrt_nonneg _).trans hsqN_mem.2)
          have hdi := (DInterval.mem_mulNat 2 (DInterval.mem_mul (ptFA_mem sqrtNI.hi) heCstar_mem)).2
          push_cast at hdi
          linarith only [hmul, hdi]
        -- Bound Term 2 (`coreHi`):
        have hnah2_mem := DInterval.mem_mulNat N (DInterval.mem_mul ha (DInterval.mem_sq hhI))
        have hden2_mem := DInterval.mem_mulNat 4
          (DInterval.mem_mul hpI (DInterval.mem_mul hspI (DInterval.mem_mul hhI (ptFA_mem sqrtAI.lo))))
        have hbrack2_mem := DInterval.mem_add evalS3DI_sound
          (DInterval.mem_divPos hnah2_pg (DInterval.mem_mulNat 3 hs5_mem) hnah2_mem)
        have hcore_di := (DInterval.mem_mul (DInterval.mem_divPos hden2_pg hm hden2_mem) hbrack2_mem).2
        push_cast at hcore_di
        have ht2_le : highTerm2 α r M_E (N : ℝ) ≤
            (DInterval.mul
              (DInterval.divPos mI
                (DInterval.mulNat 4 (DInterval.mul pI (DInterval.mul spI
                  (DInterval.mul hI (ptFA sqrtAI.lo))))))
              (DInterval.add evalS3DI
                (DInterval.divPos (DInterval.mulNat 3 s5I)
                  (DInterval.mulNat N (DInterval.mul aI (DInterval.sq hI)))))).hi.toReal := by
          unfold highTerm2
          dsimp only
          have hs5_pos := highSeriesS5_pos hr_le14
          have hbr_nn : 0 ≤ highSeriesS3 + 3 * highSeriesS5 r / ((N : ℝ) * α * highCoreSineSlope r ^ 2) := by
            positivity [highSeriesS3_pos]
          have hden_le : 4 * ((333 / 106 : ℝ) * ((4431 / 2500 : ℝ) * (highCoreSineSlope r * sqrtAI.lo.toReal))) ≤
              4 * Real.pi ^ ((3 : ℝ) / 2) * highCoreSineSlope r * Real.sqrt α := by
            have hm1 := mul_le_mul hpi32 (mul_le_mul_of_nonneg_left hsqA_mem.1 hh_pos.le)
              (mul_nonneg hh_pos.le hsqA_lo_pos.le) (by positivity)
            linarith only [hm1, show 4 * ((333 / 106 : ℝ) * ((4431 / 2500 : ℝ) *
              (highCoreSineSlope r * sqrtAI.lo.toReal))) =
              4 * (((333 / 106 : ℝ) * (4431 / 2500 : ℝ)) * (highCoreSineSlope r * sqrtAI.lo.toReal)) by ring,
              show 4 * Real.pi ^ ((3 : ℝ) / 2) * highCoreSineSlope r * Real.sqrt α =
              4 * (Real.pi ^ ((3 : ℝ) / 2) * (highCoreSineSlope r * Real.sqrt α)) by ring]
          have hq_le : M_E / (4 * Real.pi ^ ((3 : ℝ) / 2) * highCoreSineSlope r * Real.sqrt α) ≤
              M_E / (4 * ((333 / 106 : ℝ) * ((4431 / 2500 : ℝ) * (highCoreSineSlope r * sqrtAI.lo.toReal)))) :=
            div_le_div_of_nonneg_left hm_nn (by positivity) hden_le
          have hm_core := mul_le_mul_of_nonneg_right hq_le hbr_nn
          have hid_nah : (N : ℝ) * (α * highCoreSineSlope r ^ 2) =
              (N : ℝ) * α * highCoreSineSlope r ^ 2 := by ring
          rw [hid_nah] at hcore_di
          linarith only [hm_core, hcore_di]
        -- Bound Term 3 (`wingsHi`):
        have heWing_mem := mem_expNegNonnegChecked heWing
          (DInterval.mem_mulNat N (ptFA_mem (DInterval.mul aI (DInterval.mul (DInterval.sq hI) w2I)).lo))
        have ht3_le : highTerm3 α r M_E (N : ℝ) ≤
            (DInterval.mul
              (DInterval.divPos (DInterval.mul mI (ptFA sqrtNI.hi)) (DInterval.mulNat 2 (DInterval.sq pI)))
              eWing).hi.toReal := by
          unfold highTerm3; dsimp only
          rw [show -(N : ℝ) * α * highCoreSineSlope r ^ 2 * r ^ 2 =
            -((N : ℝ) * α * highCoreSineSlope r ^ 2 * r ^ 2) by ring]
          have hexp_le : Real.exp (-((N : ℝ) * α * highCoreSineSlope r ^ 2 * r ^ 2)) ≤
              Real.exp (-((N : ℝ) * (DInterval.mul aI (DInterval.mul (DInterval.sq hI) w2I)).lo.toReal)) := by
            rw [show -((N : ℝ) * α * highCoreSineSlope r ^ 2 * r ^ 2) =
              -((N : ℝ) * (α * (highCoreSineSlope r ^ 2 * r ^ 2))) by ring]
            exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hahw2_mem.1 hNR_pos.le))
          have h2p_pg : (DInterval.mulNat 2 (DInterval.sq pI)).posGuard = true := mulNat2_p2_posGuard
          have hdi := (DInterval.mem_mul
            (DInterval.mem_divPos h2p_pg (DInterval.mem_mul hm (ptFA_mem sqrtNI.hi))
              (DInterval.mem_mulNat 2 (DInterval.mem_sq hpI))) heWing_mem).2
          push_cast at hdi
          have hfrac : M_E * Real.sqrt (N : ℝ) / (2 * Real.pi ^ 2) ≤
              M_E * sqrtNI.hi.toReal / (2 * (333 / 106 : ℝ) ^ 2) :=
            div_le_div₀ (mul_nonneg hm_nn ((Real.sqrt_nonneg _).trans hsqN_mem.2))
              (mul_le_mul_of_nonneg_left hsqN_mem.2 hm_nn) (by norm_num)
              (mul_le_mul_of_nonneg_left hpi2 (by norm_num))
          exact (mul_le_mul hfrac hexp_le (Real.exp_pos _).le
            (div_nonneg (mul_nonneg hm_nn ((Real.sqrt_nonneg _).trans hsqN_mem.2)) (by norm_num))).trans hdi
        -- Bound Term 4 (`halfBase` and optional `highTerm4Opt`):
        have heKap_mem := mem_expNegNonnegChecked heKap (ptFA_mem xKap.lo)
        have hden4_mem := DInterval.mem_mulNat 2
          (DInterval.mem_mul hb4I (DInterval.mem_mul hkap_mem (ptFA_mem sqrtNI.lo)))
        have hexp4_le : Real.exp (-((N : ℝ) * highHalfPeriodKappa α d * highCutoffB ^ 2)) ≤
            Real.exp (-xKap.lo.toReal) :=
          Real.exp_le_exp.mpr (neg_le_neg hxKap_mem.1)
        have ht4_base : highTerm4 α d (N : ℝ) ≤
            (DInterval.divPos eKap
              (DInterval.mulNat 2 (DInterval.mul b4I (DInterval.mul kapI (ptFA sqrtNI.lo))))).hi.toReal := by
          unfold highTerm4 highCutoffB; dsimp only
          have hdi := (DInterval.mem_divPos hden4_pg heKap_mem hden4_mem).2
          push_cast at hdi
          have hkap_pos : 0 < highHalfPeriodKappa α d := by unfold highHalfPeriodKappa; positivity
          have hden_le : 2 * ((9 / 10 : ℝ) ^ 4 * (highHalfPeriodKappa α d * sqrtNI.lo.toReal)) ≤
              2 * (9 / 10 : ℝ) ^ 4 * highHalfPeriodKappa α d * Real.sqrt (N : ℝ) := by
            have hm1 := mul_le_mul_of_nonneg_left hsqN_mem.1
              (by positivity : 0 ≤ 2 * (9 / 10 : ℝ) ^ 4 * highHalfPeriodKappa α d)
            linarith only [hm1]
          have hquot : Real.exp (-(N : ℝ) * highHalfPeriodKappa α d * (9 / 10 : ℝ) ^ 2) /
              (2 * (9 / 10 : ℝ) ^ 4 * highHalfPeriodKappa α d * Real.sqrt (N : ℝ)) ≤
              Real.exp (-xKap.lo.toReal) /
                (2 * ((9 / 10 : ℝ) ^ 4 * (highHalfPeriodKappa α d * sqrtNI.lo.toReal))) := by
            rw [show -(N : ℝ) * highHalfPeriodKappa α d * (9 / 10 : ℝ) ^ 2 =
              -((N : ℝ) * highHalfPeriodKappa α d * highCutoffB ^ 2) by unfold highCutoffB; ring]
            exact div_le_div₀ (Real.exp_pos _).le hexp4_le (by positivity) hden_le
          exact hquot.trans hdi
        -- Bound Term 5 (`t5Hi`):
        have he5_mem := mem_expNegNonnegChecked he5 (DInterval.mem_mulNat N (ptFA_mem a2348I.lo))
        have ht5_le : highTerm5 α (N : ℝ) ≤
            (DInterval.mul (DInterval.divPos (ptFA sqrtNI.hi) (DInterval.mulNat 2 b2I)) e5).hi.toReal := by
          unfold highTerm5 highCutoffB
          have hexp5 : Real.exp (-(N : ℝ) * α * (23 / 48 : ℝ) ^ 2) ≤
              Real.exp (-((N : ℝ) * a2348I.lo.toReal)) := by
            rw [show -(N : ℝ) * α * (23 / 48 : ℝ) ^ 2 = -((N : ℝ) * (α * (23 / 48 : ℝ) ^ 2)) by ring]
            exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left ha2348_mem.1 hNR_pos.le))
          have h2b2_pg : (DInterval.mulNat 2 b2I).posGuard = true := mulNat2_b2_posGuard
          have hdi := (DInterval.mem_mul
            (DInterval.mem_divPos h2b2_pg (ptFA_mem sqrtNI.hi) (DInterval.mem_mulNat 2 hb2I))
            he5_mem).2
          push_cast at hdi
          have hfrac : Real.sqrt (N : ℝ) / (2 * (9 / 10 : ℝ) ^ 2) ≤
              sqrtNI.hi.toReal / (2 * (9 / 10 : ℝ) ^ 2) :=
            div_le_div_of_nonneg_right hsqN_mem.2 (by norm_num)
          exact (mul_le_mul hfrac hexp5 (Real.exp_pos _).le
            (div_nonneg ((Real.sqrt_nonneg _).trans hsqN_mem.2) (by norm_num))).trans hdi
        -- Bound Term 6 (`compHi`):
        have hxComp_mem : (DInterval.ofURat ⟨N, 8⟩).mem ((N : ℝ) / 8) := by
          simpa [URat.toReal] using DInterval.mem_ofURat (q := ⟨N, 8⟩) rfl
        have heComp_mem := mem_expNegNonnegChecked heComp hxComp_mem
        obtain ⟨_, _, _, _, hrtComp_anti, hrtComp_mem⟩ := ratTailDI_sound hxComp_mem hrtComp
        have hMhi_sub_mem : (DInterval.sub (ptFA MI.hi) oneI).mem (MI.hi.toReal - 1) :=
          DInterval.mem_sub (ptFA_mem MI.hi) mem_one_natG
        have hsqM1_mem := DInterval.mem_sqrtChecked hsqM1 hMhi_sub_mem
        have ht6_le : highTerm6 M (N : ℝ) ≤
            (DInterval.mul (DInterval.mul (ptFA sqrtNI.hi) eComp)
              (DInterval.add (DInterval.mulNat 2 rtComp)
                (DInterval.divNat (ptFA sqMm1.hi) 3))).hi.toReal := by
          unfold highTerm6
          have hexp6 : Real.exp (-(N : ℝ) / 8) = Real.exp (-((N : ℝ) / 8)) := by rw [neg_div]
          have hsqM_le : Real.sqrt (M - 1) ≤ sqMm1.hi.toReal :=
            (Real.sqrt_le_sqrt (by linarith [hM.2])).trans hsqM1_mem.2
          have hdi := (DInterval.mem_mul
            (DInterval.mem_mul (ptFA_mem sqrtNI.hi) heComp_mem)
            (DInterval.mem_add (DInterval.mem_mulNat 2 hrtComp_mem)
              (DInterval.mem_divNat (ptFA_mem sqMm1.hi) (by decide : 1 ≤ 3)))).2
          push_cast at hdi
          have hprod1 : Real.sqrt (N : ℝ) * Real.exp (-(N : ℝ) / 8) ≤
              sqrtNI.hi.toReal * Real.exp (-((N : ℝ) / 8)) := by
            rw [hexp6]
            exact mul_le_mul_of_nonneg_right hsqN_mem.2 (Real.exp_pos _).le
          have hprod2 : 2 * highTailRationalL ((N : ℝ) / 8) + Real.sqrt (M - 1) / 3 ≤
              2 * highTailRationalL (DInterval.ofURat ⟨N, 8⟩).lo.toReal + sqMm1.hi.toReal / 3 := by
            linarith only [hrtComp_anti, hsqM_le]
          exact (mul_le_mul hprod1 hprod2 (by positivity)
            (mul_nonneg ((Real.sqrt_nonneg _).trans hsqN_mem.2) (Real.exp_pos _).le)).trans hdi
        -- Split on `refinedOk`:
        set refinedOk : Bool := SInt.ble oneI.hi (DInterval.mulNat 4 (ptFA xKap.lo)).lo
        refine ⟨hN5, hM1, ha_pos, hd_pos, hm_nn, hr_pos, hr_le14, hg1, hg3, hg5, hg6, hg1_opt, ?_⟩
        cases href : refinedOk with
        | false =>
          have hreq_f : requireRefined = false := by
            cases requireRefined
            · rfl
            · simp [href, refinedOk] at href_req_b
          simp only [href, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hOutEq
          have hsum : highBasicSum M α d r M_E (N : ℝ) ≤ out.toReal := by
            rw [← hOutEq]
            unfold highBasicSum
            simp only [SInt.toReal_add]
            linarith only [ht1_base, ht2_le, ht3_le, ht4_base, ht5_le, ht6_le]
          exact Or.inr ⟨hreq_f,
            (highBasicSum_nonneg M ha_pos d hr_pos hr_le14 hm_nn hNR_pos.le).trans hsum, hsum⟩
        | true =>
          left
          have hg4_opt : (1 / 4 : ℝ) ≤ (N : ℝ) * highHalfPeriodKappa α d * highCutoffB ^ 2 := by
            have hle := (SInt.ble_iff_toReal_le _ _).mp href
            have hm4 := (DInterval.mem_mulNat 4 (ptFA_mem xKap.lo)).1
            push_cast at hm4
            linarith only [mem_one_natG.2, hle, hm4, hxKap_mem.1]
          -- Bound `firstHi` against `if 0 < highChordSlope M then min highTerm1 highTerm1Opt else highTerm1`:
          set slopeI := DInterval.divNat
            (DInterval.sub oneI (DInterval.divNat (DInterval.mulNat 53 Mp3) 600)) 2
          have hslope_mem : slopeI.mem (highChordSlope M) := by
            have hm0 := DInterval.mem_divNat
              (DInterval.mem_sub mem_one_natG
                (DInterval.mem_divNat (DInterval.mem_mulNat 53 hMp3) (by decide : 1 ≤ 600)))
              (by decide : 1 ≤ 2)
            unfold highChordSlope; push_cast at hm0 ⊢; exact hm0
          set firstBase := (DInterval.mulNat 2 (DInterval.mul (ptFA sqrtNI.hi) eCstar)).hi
          set firstHi : SInt :=
            if refinedOk && SInt.blt SInt.zero slopeI.lo &&
               SInt.ble oneI.hi (DInterval.mulNat (Nat.mul 2 N) (ptFA cQtrI.lo)).lo then
              match expNegNonnegChecked (DInterval.mulNat N (ptFA cQtrI.lo)),
                    ratTailDI (DInterval.divNat (DInterval.mulNat N (ptFA slopeI.lo)) 4) with
              | some eCq, some rt1 =>
                SInt.min firstBase
                  (DInterval.mul (DInterval.mulNat 2 (DInterval.mul (ptFA sqrtNI.hi) eCq)) rt1).hi
              | _, _ => firstBase
            else firstBase
          have ht1_ref : (if 0 < highChordSlope M then min (highTerm1 M (N : ℝ)) (highTerm1Opt M (N : ℝ))
              else highTerm1 M (N : ℝ)) ≤ firstHi.toReal := by
            dsimp only [firstHi]
            by_cases hcond1 : 0 < highChordSlope M <;>
              by_cases hsl_pos : (refinedOk && SInt.blt SInt.zero slopeI.lo &&
                SInt.ble oneI.hi (DInterval.mulNat (Nat.mul 2 N) (ptFA cQtrI.lo)).lo) = true <;>
              simp only [hcond1, hsl_pos, ↓reduceIte]
            · -- Both `0 < highChordSlope M` (`hcond1`) and `hsl_pos`:
              cases heCq : expNegNonnegChecked (DInterval.mulNat N (ptFA cQtrI.lo)) with
              | none => exact (min_le_left _ _).trans ht1_base
              | some eCq =>
              cases hrt1 : ratTailDI (DInterval.divNat (DInterval.mulNat N (ptFA slopeI.lo)) 4) with
              | none => exact (min_le_left _ _).trans ht1_base
              | some rt1 =>
                rw [SInt.toReal_min]
                refine min_le_min ht1_base ?_
                have heCq_mem := mem_expNegNonnegChecked heCq
                  (DInterval.mem_mulNat N (ptFA_mem cQtrI.lo))
                have hrt1_s := ratTailDI_sound
                  (show (DInterval.divNat (DInterval.mulNat N (ptFA slopeI.lo)) 4).mem
                    ((N : ℝ) * slopeI.lo.toReal / 4) by
                      simpa using DInterval.mem_divNat (DInterval.mem_mulNat N (ptFA_mem slopeI.lo))
                        (by decide : 1 ≤ 4)) hrt1
                have hsl_lo_nn : 0 ≤ (N : ℝ) * slopeI.lo.toReal / 4 := hrt1_s.1
                have hsl_act_ge : (N : ℝ) * slopeI.lo.toReal / 4 ≤ (N : ℝ) * highChordSlope M / 4 :=
                  div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hslope_mem.1 hNR_pos.le) (by norm_num)
                have hrt1_act : highTailRationalL ((N : ℝ) * highChordSlope M / 4) ≤
                    highTailRationalL (DInterval.divNat (DInterval.mulNat N (ptFA slopeI.lo)) 4).lo.toReal :=
                  (highTailRationalL_anti hsl_lo_nn hsl_act_ge).trans hrt1_s.2.2.2.2.1
                have hexp1' : Real.exp (-(N : ℝ) * highChordCq M) ≤
                    Real.exp (-((N : ℝ) * cQtrI.lo.toReal)) := by
                  rw [neg_mul]
                  exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hcQtr_mem.1 hNR_pos.le))
                have hdi := (DInterval.mem_mul
                  (DInterval.mem_mulNat 2 (DInterval.mem_mul (ptFA_mem sqrtNI.hi) heCq_mem))
                  hrt1_s.2.2.2.2.2).2
                push_cast at hdi
                unfold highTerm1Opt
                have hm1 := mul_le_mul (by linarith [hsqN_mem.2] : 2 * Real.sqrt (N : ℝ) ≤ 2 * sqrtNI.hi.toReal)
                  hexp1' (Real.exp_pos _).le (by linarith [Real.sqrt_nonneg (N : ℝ), hsqN_mem.2])
                have hm2 := mul_le_mul hm1 hrt1_act (highTailRationalL_pos (by positivity)).le
                  (mul_nonneg (by linarith [Real.sqrt_nonneg (N : ℝ), hsqN_mem.2]) (Real.exp_pos _).le)
                rw [← mul_assoc] at hdi
                exact hm2.trans hdi
            · -- `0 < highChordSlope M` (`hcond1`), `¬ hsl_pos`:
              exact (min_le_left _ _).trans ht1_base
            · -- Impossible: `¬ (0 < highChordSlope M)` (`hcond1`) and `hsl_pos = true`:
              exfalso
              simp only [Bool.and_eq_true] at hsl_pos
              have hsl0 : 0 < slopeI.lo.toReal := sint_blt_zero hsl_pos.1.2
              exact hcond1 (hsl0.trans_le hslope_mem.1)
            · exact ht1_base
          -- Bound `halfHi` against `min highTerm4 highTerm4Opt`:
          set halfBase := (DInterval.divPos eKap
            (DInterval.mulNat 2 (DInterval.mul b4I (DInterval.mul kapI (ptFA sqrtNI.lo))))).hi
          set halfHi : SInt :=
            if refinedOk then
              match ratTailDI (ptFA xKap.lo) with
              | some rt4 =>
                SInt.min halfBase
                  (DInterval.divPos (DInterval.mul (ptFA sqrtNI.hi) (DInterval.mul eKap rt4))
                    (DInterval.mulNat 2 b2I)).hi
              | none => halfBase
            else halfBase
          have ht4_ref : min (highTerm4 α d (N : ℝ)) (highTerm4Opt α d (N : ℝ)) ≤ halfHi.toReal := by
            dsimp only [halfHi]
            simp only [href, ↓reduceIte]
            cases hrt4 : ratTailDI (ptFA xKap.lo) with
            | none => exact (min_le_left _ _).trans ht4_base
            | some rt4 =>
              rw [SInt.toReal_min]
              refine min_le_min ht4_base ?_
              have hrt4_s := ratTailDI_sound (ptFA_mem xKap.lo) hrt4
              have hrt4_act : highTailRationalL ((N : ℝ) * highHalfPeriodKappa α d * highCutoffB ^ 2) ≤
                  highTailRationalL (ptFA xKap.lo).lo.toReal :=
                (highTailRationalL_anti hrt4_s.1 hxKap_mem.1).trans hrt4_s.2.2.2.2.1
              have h2b2_pg : (DInterval.mulNat 2 b2I).posGuard = true := mulNat2_b2_posGuard
              have hdi := (DInterval.mem_divPos h2b2_pg
                (DInterval.mem_mul (ptFA_mem sqrtNI.hi) (DInterval.mem_mul heKap_mem hrt4_s.2.2.2.2.2))
                (DInterval.mem_mulNat 2 hb2I)).2
              push_cast at hdi
              unfold highTerm4Opt highCutoffB; dsimp only
              rw [show -(N : ℝ) * highHalfPeriodKappa α d * (9 / 10 : ℝ) ^ 2 =
                -((N : ℝ) * highHalfPeriodKappa α d * highCutoffB ^ 2) by unfold highCutoffB; ring,
                show (N : ℝ) * highHalfPeriodKappa α d * (9 / 10 : ℝ) ^ 2 =
                (N : ℝ) * highHalfPeriodKappa α d * highCutoffB ^ 2 by unfold highCutoffB; ring]
              have hm1 := mul_le_mul hsqN_mem.2 hexp4_le (Real.exp_pos _).le
                ((Real.sqrt_nonneg _).trans hsqN_mem.2)
              have hm2 := mul_le_mul hm1 hrt4_act
                (highTailRationalL_pos (hrt4_s.1.trans hxKap_mem.1)).le
                (mul_nonneg ((Real.sqrt_nonneg _).trans hsqN_mem.2) (Real.exp_pos _).le)
              have hquot := div_le_div_of_nonneg_right hm2 (by norm_num : (0 : ℝ) ≤ 2 * (9 / 10 : ℝ) ^ 2)
              rw [← mul_assoc] at hdi
              exact hquot.trans hdi
          have hOutEq' : (SInt.add (SInt.add (SInt.add (SInt.add (SInt.add firstHi
              (DInterval.mul
                (DInterval.divPos mI
                  (DInterval.mulNat 4 (DInterval.mul pI (DInterval.mul spI
                    (DInterval.mul hI (ptFA sqrtAI.lo))))))
                (DInterval.add evalS3DI
                  (DInterval.divPos (DInterval.mulNat 3 s5I)
                    (DInterval.mulNat N (DInterval.mul aI (DInterval.sq hI)))))).hi)
              (DInterval.mul
                (DInterval.divPos (DInterval.mul mI (ptFA sqrtNI.hi)) (DInterval.mulNat 2 (DInterval.sq pI)))
                eWing).hi)
              halfHi)
              (DInterval.mul (DInterval.divPos (ptFA sqrtNI.hi) (DInterval.mulNat 2 b2I)) e5).hi)
              (DInterval.mul (DInterval.mul (ptFA sqrtNI.hi) eComp)
                (DInterval.add (DInterval.mulNat 2 rtComp)
                  (DInterval.divNat (ptFA sqMm1.hi) 3))).hi) = out := hOutEq
          have hsum_ref : highRefinedSum M α d r M_E (N : ℝ) ≤ out.toReal := by
            rw [← hOutEq']
            unfold highRefinedSum
            simp only [SInt.toReal_add]
            linarith only [ht1_ref, ht2_le, ht3_le, ht4_ref, ht5_le, ht6_le]
          exact ⟨hg4_opt,
            (highRefinedSum_nonneg M ha_pos d hr_pos hr_le14 hm_nn hNR_pos.le).trans hsum_ref,
            hsum_ref⟩

/-- Soundness of `highBestDI`: witnesses a window `w ∈ pool` whose `highPriceOneDI` bound is `≤ out`. -/
theorem highBestDI_sound {requireRefined : Bool} {N : Nat}
    {MI aI dI mI : DInterval} {pool : List URat} {out : SInt}
    {M α d M_E : ℝ}
    (hM : MI.mem M) (ha : aI.mem α) (hd : dI.mem d) (hm : mI.mem M_E)
    (h : highBestDI requireRefined N MI aI dI mI pool = some out) :
    ∃ w ∈ pool, ∃ v : SInt,
      highPriceOneDI requireRefined N MI aI dI w mI = some v ∧ v.toReal ≤ out.toReal ∧
      let r := w.toReal
      5 ≤ N ∧ 1 ≤ M ∧ 0 < α ∧ 0 < d ∧ 0 ≤ M_E ∧ 0 < r ∧ r ≤ 1 / 4 ∧
        1 ≤ 2 * (N : ℝ) * highCStar M ∧
        1 ≤ 2 * (N : ℝ) * (α * highCoreSineSlope r ^ 2 * r ^ 2) ∧
        1 ≤ 2 * (N : ℝ) * (α * (23 / 48 : ℝ) ^ 2) ∧
        1 ≤ 2 * (N : ℝ) * (1 / 8 : ℝ) ∧
        (0 < highChordSlope M → 1 ≤ 2 * (N : ℝ) * highChordCq M) ∧
        ((1 / 4 : ℝ) ≤ (N : ℝ) * highHalfPeriodKappa α d * highCutoffB ^ 2 ∧
           0 ≤ v.toReal ∧ highRefinedSum M α d r M_E (N : ℝ) ≤ v.toReal ∨
         requireRefined = false ∧
           0 ≤ v.toReal ∧ highBasicSum M α d r M_E (N : ℝ) ≤ v.toReal) := by
  unfold highBestDI at h
  have hfold_eq : ∀ (ws : List URat) (acc : Option SInt) (res : SInt),
      ws.foldl (fun acc w =>
        match highPriceOneDI requireRefined N MI aI dI w mI with
        | none => acc
        | some v => match acc with | none => some v | some b => some (SInt.min b v)) acc = some res →
      (acc = some res) ∨
      (∃ w ∈ ws, highPriceOneDI requireRefined N MI aI dI w mI = some res) := by
    intro ws
    induction ws with
    | nil => intro acc res hf; exact Or.inl hf
    | cons w rest ih =>
      intro acc res hf
      simp only [List.foldl_cons] at hf
      cases hp : highPriceOneDI requireRefined N MI aI dI w mI with
      | none =>
        rw [hp] at hf
        rcases ih acc res hf with hacc | ⟨w', hw', hp'⟩
        · exact Or.inl hacc
        · exact Or.inr ⟨w', List.mem_cons_of_mem _ hw', hp'⟩
      | some v =>
        rw [hp] at hf
        cases acc with
        | none =>
          rcases ih (some v) res hf with hacc | ⟨w', hw', hp'⟩
          · injection hacc with hEq; subst hEq
            exact Or.inr ⟨w, List.mem_cons_self, hp⟩
          · exact Or.inr ⟨w', List.mem_cons_of_mem _ hw', hp'⟩
        | some b0 =>
          rcases ih (some (SInt.min b0 v)) res hf with hacc | ⟨w', hw', hp'⟩
          · injection hacc with hEq
            rcases sint_min_eq_or b0 v with hm_eq | hm_eq
            · rw [hm_eq] at hEq; subst hEq; exact Or.inl rfl
            · rw [hm_eq] at hEq; subst hEq; exact Or.inr ⟨w, List.mem_cons_self, hp⟩
          · exact Or.inr ⟨w', List.mem_cons_of_mem _ hw', hp'⟩
  rcases hfold_eq pool none out h with hnone | ⟨w, hw, hp⟩
  · cases hnone
  · exact ⟨w, hw, out, hp, le_rfl, highPriceOneDI_sound hM ha hd hm hp⟩

set_option maxHeartbeats 600000 in
/-- Soundness of `sixthDI`: encloses `(triangleLowL0, triangleLowLH, pairedLowL2)` at floor `N ≥ 3`. -/
theorem sixthDI_sound {N : Nat} {RI MI gI etacI : DInterval}
    {l0Hi lhHi l2Hi : SInt} {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {R M g E₅ : ℝ}
    (hsupp : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ R)
    (hM_le : fourthMoment P ≤ M) (hg_le : |thirdSignedMoment P| ≤ g)
    (hE5_le : fifthAbsoluteMoment P ≤ E₅)
    (hRI : RI.mem R) (hMI : MI.mem M) (hgI : gI.mem g) (hetacI : etacI.mem E₅)
    (h : sixthDI N RI MI gI etacI = some (l0Hi, lhHi, l2Hi)) :
    2 < (N : ℝ) ∧ g ≤ 37 / 20 ∧ 0 ≤ l0Hi.toReal ∧ 0 ≤ lhHi.toReal ∧ 0 ≤ l2Hi.toReal ∧
      ∃ A Z M₆ c₀ c₁ a₀ b₀ : ℝ,
        |fourierCoeffA P| ≤ A ∧ |fourierCoeffZ P| ≤ Z ∧ sixthMoment P ≤ M₆ ∧
        lowLambda (N : ℝ) ≤ c₀ ∧ lowLambda (N : ℝ) / 2 ≤ c₁ ∧
        0 < a₀ ∧ a₀ ≤ ((N : ℝ) - 1) / (2 * (N : ℝ)) ∧
        0 < b₀ ∧ b₀ ≤ (45 - M) * (1 - 2 / (N : ℝ)) / 96 ∧
        triangleLowL0 c₀ c₁ Z A g ≤ l0Hi.toReal ∧
        triangleLowLH c₀ A g ≤ lhHi.toReal ∧
        pairedLowL2 A Z M₆ g a₀ b₀ ≤ l2Hi.toReal := by
  let a0I := DInterval.ofURat ⟨Nat.sub N 1, Nat.mul 2 N⟩
  let denC0 := DInterval.mulNat 16 (DInterval.pow (ptFA a0I.lo) 3)
  let c0Sq := DInterval.divPos (DInterval.ofURat ⟨22, 7⟩) denC0
  cases hc0 : DInterval.sqrtChecked c0Sq with
  | none =>
    unfold sixthDI at h
    obtain ⟨_, h⟩ := guard_none_eq_some h
    obtain ⟨_, h⟩ := guard_none_eq_some h
    obtain ⟨_, h⟩ := guard_none_eq_some h
    have h := letFun_eq_elim h
    rw [show DInterval.sqrtChecked
      (DInterval.divPos (DInterval.ofURat ⟨22, 7⟩)
        (DInterval.mulNat 16 (DInterval.pow (ptFA (DInterval.ofURat ⟨Nat.sub N 1, Nat.mul 2 N⟩).lo) 3))) =
      none from hc0] at h
    cases h
  | some c0I =>
    unfold sixthDI at h
    obtain ⟨hg0, h⟩ := guard_none_eq_some h
    obtain ⟨hab_pg, h⟩ := guard_none_eq_some h
    obtain ⟨hdenC0_pg, h⟩ := guard_none_eq_some h
    have h := letFun_eq_elim h
    rw [show DInterval.sqrtChecked
      (DInterval.divPos (DInterval.ofURat ⟨22, 7⟩)
        (DInterval.mulNat 16 (DInterval.pow (ptFA (DInterval.ofURat ⟨Nat.sub N 1, Nat.mul 2 N⟩).lo) 3))) =
      some c0I from hc0] at h
    obtain ⟨hdenL2_pg, h⟩ := guard_none_eq_some h
    have htup := Option.some.inj h
    rcases Prod.mk.inj htup with ⟨hl0_eq, htup2⟩
    rcases Prod.mk.inj htup2 with ⟨hlh_eq, hl2_eq⟩
    simp only [Bool.and_eq_true] at hg0 hab_pg
    rcases hg0 with ⟨⟨⟨⟨⟨⟨⟨⟨hN3_b, hR_pg⟩, hetac_nng⟩, hM1_b⟩, _⟩, hM111_b⟩, hg_nng⟩, _⟩, hg37_b⟩
    rcases hab_pg with ⟨⟨ha0_pg, hb0_pg⟩, hb0_lt⟩
    rw [Bool.and_eq_true] at hdenL2_pg
    have hN3 : 3 ≤ N := Nat.le_of_ble_eq_true hN3_b
    have hN2 : 2 < (N : ℝ) := by exact_mod_cast (by omega : 2 < N)
    have hNR_pos : (0 : ℝ) < (N : ℝ) := by linarith
    have hR_pos : 0 < R := ((DInterval.posGuard_iff RI).mp hR_pg).trans_le hRI.1
    have hg_nn : 0 ≤ g := (abs_nonneg _).trans hg_le
    have hg_hi_37 : g ≤ 37 / 20 :=
      hgI.2.trans (((SInt.ble_iff_toReal_le _ _).mp hg37_b).trans mem_37_20_uratG.1)
    have hg_hi_mem : (ptFA gI.hi).mem gI.hi.toReal := ptFA_mem gI.hi
    have hg_le_hi : |thirdSignedMoment P| ≤ gI.hi.toReal := hg_le.trans hgI.2
    have hg_hi_nn : 0 ≤ gI.hi.toReal := hg_nn.trans hgI.2
    have hg_hi_37' : gI.hi.toReal ≤ 37 / 20 :=
      ((SInt.ble_iff_toReal_le _ _).mp hg37_b).trans mem_37_20_uratG.1
    let oneI := DInterval.ofNat 1
    let halfI := DInterval.ofURat ⟨1, 2⟩
    let zLinHi := (DInterval.add etacI (DInterval.mulNat 10 (ptFA gI.hi))).hi
    let twoG := DInterval.mulNat 2 (ptFA gI.hi)
    let r0I : DInterval := ⟨SInt.max RI.lo twoG.lo, SInt.max RI.hi twoG.hi⟩
    let rgDiff := DInterval.sub r0I (ptFA gI.hi)
    let zHi : SInt :=
      if SInt.ble MI.hi (DInterval.ofNat 5).lo && rgDiff.posGuard then
        let tenSub2M := DInterval.sub (DInterval.ofNat 10) (DInterval.mulNat 2 MI)
        let tq := DInterval.divPos tenSub2M (DInterval.mulNat 2 rgDiff)
        let tStar : DInterval := ⟨SInt.min gI.hi tq.lo, SInt.min gI.hi tq.hi⟩
        let zQuad := DInterval.sub
          (DInterval.add (DInterval.mul r0I (DInterval.sub MI oneI)) (DInterval.mul tenSub2M tStar))
          (DInterval.mul rgDiff (DInterval.sq tStar))
        SInt.min zLinHi zQuad.hi
      else zLinHi
    let ZI := DInterval.divNat (ptFA (SInt.maxZero zHi)) 120
    let max2Mm3 := SInt.max (DInterval.ofNat 2).hi (DInterval.sub (ptFA MI.hi) (DInterval.ofNat 3)).hi
    let AI := DInterval.divNat (ptFA max2Mm3) 24
    let g2I := DInterval.sq (ptFA gI.hi)
    let EI := DInterval.add
      (DInterval.add (DInterval.divNat (DInterval.mul RI etacI) 720) (DInterval.divNat g2I 72))
      (DInterval.divNat (DInterval.pow (DInterval.add halfI (DInterval.divNat g2I 144)) 3) 5)
    let BI := DInterval.add AI (DInterval.add (DInterval.divNat ZI 2) (DInterval.divNat EI 4))
    let b0I := DInterval.divNat
      (DInterval.mul (DInterval.sub (DInterval.ofNat 45) MI) (DInterval.ofURat ⟨Nat.sub N 2, N⟩)) 96
    -- Establish `|a| ≤ A`, `|z| ≤ Z`, `sixthMoment P ≤ R * E₅`:
    have h4 := integrable_fourth_of_ae_abs_le hsupp
    have h5 := integrable_abs_pow_of_ae_abs_le hsupp 5
    have h6 := integrable_sixth_of_ae_abs_le hsupp
    -- Clean choice of `A, Z, M₆`:
    let A_val : ℝ := max2Mm3.toReal / 24
    have hAI_mem : AI.mem A_val := by
      simpa [A_val] using DInterval.mem_divNat (ptFA_mem max2Mm3) (by decide : 1 ≤ 24)
    have hA_bound : |fourierCoeffA P| ≤ A_val := by
      have ha_raw : |fourierCoeffA P| ≤ max 2 (M - 3) / 24 := by
        unfold fourierCoeffA
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 24)]
        refine div_le_div_of_nonneg_right (abs_le.mpr ⟨?_, ?_⟩) (by norm_num)
        · linarith [le_max_right (2 : ℝ) (M - 3)]
        · have h1m4 : 1 ≤ fourthMoment P := by
            linarith [hP.fourthMoment_ge_one_add_sq_thirdSignedMoment h4, sq_nonneg (thirdSignedMoment P)]
          linarith [le_max_left (2 : ℝ) (M - 3)]
      have hmx : max 2 (M - 3) ≤ max2Mm3.toReal := by
        dsimp [max2Mm3]; rw [SInt.toReal_max]
        exact max_le_max mem_two_natG.2
          ((by linarith [hMI.2] : M - 3 ≤ MI.hi.toReal - 3).trans
            (DInterval.mem_sub (ptFA_mem MI.hi) mem_three_natG).2)
      exact ha_raw.trans (div_le_div_of_nonneg_right hmx (by norm_num))
    let Z_val : ℝ := (SInt.maxZero zHi).toReal / 120
    have hZI_mem : ZI.mem Z_val := by
      simpa [Z_val] using DInterval.mem_divNat (ptFA_mem (SInt.maxZero zHi)) (by decide : 1 ≤ 120)
    have hZ_nn : 0 ≤ Z_val := by
      dsimp [Z_val]; rw [SInt.toReal_maxZero]; exact div_nonneg (le_max_left 0 _) (by norm_num)
    have hZ_bound : |fourierCoeffZ P| ≤ Z_val := by
      have hz_lin : 120 * |fourierCoeffZ P| ≤ zLinHi.toReal := by
        have h120 : 120 * |fourierCoeffZ P| = |10 * thirdSignedMoment P - fifthSignedMoment P| := by
          unfold fourierCoeffZ; rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 120)]; ring
        have htri : |10 * thirdSignedMoment P - fifthSignedMoment P| ≤
            E₅ + 10 * gI.hi.toReal := by
          calc |10 * thirdSignedMoment P - fifthSignedMoment P|
              = |10 * thirdSignedMoment P + -fifthSignedMoment P| := by ring_nf
            _ ≤ |10 * thirdSignedMoment P| + |-fifthSignedMoment P| := abs_add_le _ _
            _ = 10 * |thirdSignedMoment P| + |fifthSignedMoment P| := by
                rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10), abs_neg]
            _ ≤ E₅ + 10 * gI.hi.toReal := by
                linarith [abs_fifthSignedMoment_le_fifthAbsoluteMoment P, hE5_le, hg_le_hi]
        have hdi := (DInterval.mem_add hetacI (DInterval.mem_mulNat 10 hg_hi_mem)).2
        push_cast at hdi; linarith only [h120, htri, hdi]
      have hz_zHi : 120 * |fourierCoeffZ P| ≤ (SInt.maxZero zHi).toReal := by
        rw [SInt.toReal_maxZero]; refine le_trans ?_ (le_max_right (0 : ℝ) _)
        dsimp only [zHi]
        split_ifs with hqcond
        · rw [Bool.and_eq_true] at hqcond
          rw [SInt.toReal_min]
          refine le_min hz_lin ?_
          have hM5 : M ≤ 5 :=
            hMI.2.trans (((SInt.ble_iff_toReal_le _ _).mp hqcond.1).trans (DInterval.mem_ofNat 5).1)
          have hr0_mem : r0I.mem (max R (2 * gI.hi.toReal)) :=
            mem_maxDI_G hRI (by simpa using DInterval.mem_mulNat 2 hg_hi_mem)
          have hrg_mem : rgDiff.mem (max R (2 * gI.hi.toReal) - gI.hi.toReal) :=
            DInterval.mem_sub hr0_mem hg_hi_mem
          have h2rg_pg := posGuard_mulNat_di (by decide : 1 ≤ 2) hqcond.2
          have h10m2M := DInterval.mem_sub (DInterval.mem_ofNat 10) (DInterval.mem_mulNat 2 hMI)
          push_cast at h10m2M
          have htStar_mem := mem_minDI_G hg_hi_mem
            (DInterval.mem_divPos h2rg_pg h10m2M (by simpa using DInterval.mem_mulNat 2 hrg_mem))
          have hzQuad_mem := DInterval.mem_sub
            (DInterval.mem_add (DInterval.mem_mul hr0_mem (DInterval.mem_sub hMI mem_one_natG))
              (DInterval.mem_mul h10m2M htStar_mem))
            (DInterval.mem_mul hrg_mem (DInterval.mem_sq htStar_mem))
          have hzr : 120 * |fourierCoeffZ P| ≤ pearsonZr R M gI.hi.toReal := by
            have hRr₀ : R ≤ max R (2 * gI.hi.toReal) := le_max_left _ _
            have hr₀γ : 2 * |thirdSignedMoment P| ≤ max R (2 * gI.hi.toReal) :=
              (by linarith [hg_le_hi] : 2 * |thirdSignedMoment P| ≤ 2 * gI.hi.toReal).trans (le_max_right _ _)
            exact (hP.one_hundred_twenty_abs_fourierCoeffZ_le_max_cubics hsupp hRr₀ hM_le hr₀γ).trans
              (max_pearsonCubics_le_pearsonZr M hR_pos (abs_nonneg _) hg_le_hi)
          unfold pearsonZr at hzr
          simp only [hM5, ↓reduceIte] at hzr
          exact hzr.trans hzQuad_mem.2
        · exact hz_lin
      dsimp [Z_val]; linarith
    have hm6_bound : sixthMoment P ≤ R * E₅ := by
      have hae : ∀ᵐ x ∂(P : Measure ℝ), x ^ 6 ≤ R * |x| ^ 5 := by
        filter_upwards [hsupp] with x hx
        have hx6 : x ^ 6 = |x| * |x| ^ 5 := by
          have hid : |x| * |x| ^ 5 = (|x| ^ 2) ^ 3 := by ring
          rw [hid, sq_abs]; ring
        rw [hx6]; exact mul_le_mul_of_nonneg_right hx (by positivity)
      calc sixthMoment P ≤ ∫ x : ℝ, R * |x| ^ 5 ∂(P : Measure ℝ) :=
            integral_mono_ae h6 (h5.const_mul R) hae
        _ = R * fifthAbsoluteMoment P := by rw [integral_const_mul]; rfl
        _ ≤ R * E₅ := mul_le_mul_of_nonneg_left hE5_le hR_pos.le
    -- `a₀`, `b₀`, `c₀`, `c₁`:
    have ha0_pos : 0 < a0I.lo.toReal := (DInterval.posGuard_iff a0I).mp ha0_pg
    have hb0_pos : 0 < b0I.lo.toReal := (DInterval.posGuard_iff b0I).mp hb0_pg
    have ha0_le : a0I.lo.toReal ≤ ((N : ℝ) - 1) / (2 * (N : ℝ)) := by
      have hm0 := (DInterval.mem_ofURat (q := ⟨Nat.sub N 1, Nat.mul 2 N⟩)
        (by dsimp [URat.valid]; exact Nat.ble_eq_true_of_le (by change 1 ≤ 2 * N; omega))).1
      unfold URat.toReal at hm0
      simp only [Nat.sub_eq, Nat.mul_eq] at hm0
      push_cast [Nat.cast_sub (by omega : 1 ≤ N)] at hm0
      exact hm0
    have hb0_le : b0I.lo.toReal ≤ (45 - M) * (1 - 2 / (N : ℝ)) / 96 := by
      have hrat_mem := DInterval.mem_ofURat (q := ⟨Nat.sub N 2, N⟩)
        (by dsimp [URat.valid]; exact Nat.ble_eq_true_of_le (by omega))
      have hrat_eq : (⟨Nat.sub N 2, N⟩ : URat).toReal = 1 - 2 / (N : ℝ) := by
        unfold URat.toReal; simp only [Nat.sub_eq]
        push_cast [Nat.cast_sub (by omega : 2 ≤ N)]
        field_simp [hNR_pos.ne']
      rw [hrat_eq] at hrat_mem
      have hm0 := (DInterval.mem_divNat
        (DInterval.mem_mul (DInterval.mem_sub (DInterval.mem_ofNat 45) hMI) hrat_mem)
        (by decide : 1 ≤ 96)).1
      push_cast at hm0; exact hm0
    have hc0_le : lowLambda (N : ℝ) ≤ c0I.hi.toReal := by
      have h227 : (DInterval.ofURat ⟨22, 7⟩).mem (22 / 7 : ℝ) := by
        simpa [URat.toReal] using DInterval.mem_ofURat (q := ⟨22, 7⟩) (by decide)
      have hden_mem := DInterval.mem_mulNat 16 (DInterval.mem_pow (ptFA_mem a0I.lo) 3)
      have hdiv_mem := DInterval.mem_divPos hdenC0_pg h227 hden_mem
      have hsq_mem := DInterval.mem_sqrtChecked hc0 hdiv_mem
      push_cast at hdiv_mem hsq_mem
      have hlam_sq : lowLambda (N : ℝ) ^ 2 ≤ (22 / 7 : ℝ) / (16 * a0I.lo.toReal ^ 3) := by
        unfold lowLambda
        have hN_sub : 0 < (N : ℝ) - 1 := by linarith
        rw [mul_pow, Real.sq_sqrt (by positivity),
          rpow_three_halves_eq_mul_sqrt_low (div_nonneg hNR_pos.le hN_sub.le),
          mul_pow, Real.sq_sqrt (div_nonneg hNR_pos.le hN_sub.le)]
        have ha0_cub : a0I.lo.toReal ^ 3 ≤ (((N : ℝ) - 1) / (2 * (N : ℝ))) ^ 3 :=
          pow_le_pow_left₀ ha0_pos.le ha0_le 3
        have hpi_le : Real.pi ≤ 22 / 7 := by linarith [Real.pi_lt_d6]
        have hid : (Real.pi / 2) * (((N : ℝ) / ((N : ℝ) - 1)) ^ 2 * ((N : ℝ) / ((N : ℝ) - 1))) =
            Real.pi / (16 * (((N : ℝ) - 1) / (2 * (N : ℝ))) ^ 3) := by
          field_simp [hNR_pos.ne', hN_sub.ne']; ring
        rw [hid]
        exact (div_le_div_of_nonneg_left Real.pi_pos.le (by positivity)
          (mul_le_mul_of_nonneg_left ha0_cub (by norm_num))).trans
          (div_le_div_of_nonneg_right hpi_le (by positivity))
      exact (Real.le_sqrt_of_sq_le hlam_sq).trans hsq_mem.2
    set c1Hi := (DInterval.divNat (ptFA c0I.hi) 2).hi
    have hc1_le : lowLambda (N : ℝ) / 2 ≤ c1Hi.toReal :=
      (div_le_div_of_nonneg_right hc0_le (by norm_num)).trans
        (by simpa using (DInterval.mem_divNat (ptFA_mem c0I.hi) (by decide : 1 ≤ 2)).2)
    -- `triangleLowL0`, `triangleLowLH`, `pairedLowL2`:
    have hg_mono_l0 : triangleLowL0 c0I.hi.toReal c1Hi.toReal Z_val A_val g ≤
        triangleLowL0 c0I.hi.toReal c1Hi.toReal Z_val A_val gI.hi.toReal := by
      unfold triangleLowL0
      have hc0_nn : 0 ≤ c0I.hi.toReal := (lowLambda_pos (by linarith)).le.trans hc0_le
      have hc1_nn : 0 ≤ c1Hi.toReal := (half_pos (lowLambda_pos (by linarith))).le.trans hc1_le
      have hA_nn : 0 ≤ A_val := (abs_nonneg _).trans hA_bound
      have hg3_le : g ^ 3 ≤ gI.hi.toReal ^ 3 := pow_le_pow_left₀ hg_nn hgI.2 3
      have h1 : c1Hi.toReal * A_val * g ≤ c1Hi.toReal * A_val * gI.hi.toReal :=
        mul_le_mul_of_nonneg_left hgI.2 (mul_nonneg hc1_nn hA_nn)
      linarith
    have hl0_di := (DInterval.mem_add
      (DInterval.mem_add (DInterval.mem_mul (ptFA_mem c0I.hi) hZI_mem)
        (DInterval.mem_mul (ptFA_mem c1Hi) (DInterval.mem_mul hAI_mem hg_hi_mem)))
      (DInterval.mem_mul (by simpa [URat.toReal] using DInterval.mem_ofURat (q := ⟨251, 17280⟩) (by decide))
        (DInterval.mem_pow hg_hi_mem 3))).2
    have hlh_di := (DInterval.mem_add (DInterval.mem_mul (ptFA_mem c0I.hi) hAI_mem)
      (DInterval.mem_mul (by simpa [URat.toReal] using DInterval.mem_ofURat (q := ⟨251, 4800⟩) (by decide))
        (DInterval.mem_sq hg_hi_mem))).2
    have hg2_mem : g2I.mem (gI.hi.toReal ^ 2) := DInterval.mem_sq hg_hi_mem
    have hEI_mem : EI.mem (pairedLowE (R * E₅) gI.hi.toReal) := by
      unfold pairedLowE
      have hmE := DInterval.mem_add
        (DInterval.mem_add (DInterval.mem_divNat (DInterval.mem_mul hRI hetacI) (by decide : 1 ≤ 720))
          (DInterval.mem_divNat hg2_mem (by decide : 1 ≤ 72)))
        (DInterval.mem_divNat
          (DInterval.mem_pow (DInterval.mem_add mem_half_uratG
            (DInterval.mem_divNat hg2_mem (by decide : 1 ≤ 144))) 3)
          (by decide : 1 ≤ 5))
      push_cast at hmE; exact hmE
    have hBI_mem : BI.mem (pairedLowB A_val Z_val (R * E₅) gI.hi.toReal) := by
      unfold pairedLowB
      have hmB := DInterval.mem_add hAI_mem
        (DInterval.mem_add (DInterval.mem_divNat hZI_mem (by decide : 1 ≤ 2))
          (DInterval.mem_divNat hEI_mem (by decide : 1 ≤ 4)))
      push_cast at hmB; rwa [← add_assoc] at hmB
    have hl2_di := (DInterval.mem_add
      (DInterval.mem_divPos hdenL2_pg.1 hEI_mem (DInterval.mem_mulNat 2 (DInterval.mem_sq (ptFA_mem a0I.lo))))
      (DInterval.mem_divPos hdenL2_pg.2 (DInterval.mem_sq hBI_mem)
        (DInterval.mem_mulNat 2 (DInterval.mem_pow (ptFA_mem b0I.lo) 3)))).2
    push_cast at hl2_di
    have hE_mono : pairedLowE (R * E₅) g ≤ pairedLowE (R * E₅) gI.hi.toReal := by
      unfold pairedLowE
      have hg2_le : g ^ 2 ≤ gI.hi.toReal ^ 2 := pow_le_pow_left₀ hg_nn hgI.2 2
      have hp3_le : (1 / 2 + g ^ 2 / 144) ^ 3 ≤ (1 / 2 + gI.hi.toReal ^ 2 / 144) ^ 3 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 3
      linarith
    have hM6_nn : 0 ≤ R * E₅ := (sixthMoment_nonneg P).trans hm6_bound
    have hA_nn : 0 ≤ A_val := (abs_nonneg _).trans hA_bound
    have hB_mono : pairedLowB A_val Z_val (R * E₅) g ≤ pairedLowB A_val Z_val (R * E₅) gI.hi.toReal := by
      unfold pairedLowB; linarith [hE_mono]
    have hl2_mono : pairedLowL2 A_val Z_val (R * E₅) g a0I.lo.toReal b0I.lo.toReal ≤
        pairedLowL2 A_val Z_val (R * E₅) gI.hi.toReal a0I.lo.toReal b0I.lo.toReal := by
      unfold pairedLowL2
      have hB_nn := pairedLowB_nonneg hA_nn hZ_nn hM6_nn g
      have hB2_le := pow_le_pow_left₀ hB_nn hB_mono 2
      exact add_le_add (div_le_div_of_nonneg_right hE_mono (by positivity))
        (div_le_div_of_nonneg_right hB2_le (by positivity))
    have hl0_bound : triangleLowL0 c0I.hi.toReal c1Hi.toReal Z_val A_val g ≤ l0Hi.toReal := by
      have h1 : triangleLowL0 c0I.hi.toReal c1Hi.toReal Z_val A_val gI.hi.toReal =
          (c0I.hi.toReal * Z_val + c1Hi.toReal * (A_val * gI.hi.toReal)) +
            (251 / 17280 : ℝ) * gI.hi.toReal ^ 3 := by
        unfold triangleLowL0; ring
      exact (hg_mono_l0.trans_eq h1).trans (hl0_di.trans_eq (congrArg SInt.toReal hl0_eq))
    have hlh_bound : triangleLowLH c0I.hi.toReal A_val g ≤ lhHi.toReal := by
      have hg2_le : g ^ 2 ≤ gI.hi.toReal ^ 2 := pow_le_pow_left₀ hg_nn hgI.2 2
      have hmono : triangleLowLH c0I.hi.toReal A_val g ≤
          c0I.hi.toReal * A_val + (251 / 4800 : ℝ) * gI.hi.toReal ^ 2 := by
        unfold triangleLowLH; linarith only [hg2_le]
      exact hmono.trans (hlh_di.trans_eq (congrArg SInt.toReal hlh_eq))
    have hl2_bound : pairedLowL2 A_val Z_val (R * E₅) g a0I.lo.toReal b0I.lo.toReal ≤ l2Hi.toReal := by
      unfold pairedLowL2 at hl2_mono ⊢
      exact hl2_mono.trans (hl2_di.trans_eq (congrArg SInt.toReal hl2_eq))
    exact ⟨hN2, hg_hi_37,
      (triangleLowL0_nonneg_of_lowLambda (by linarith) hc0_le hc1_le hZ_nn hA_nn hg_nn).trans hl0_bound,
      (triangleLowLH_nonneg_of_lowLambda (by linarith) hc0_le hA_nn g).trans hlh_bound,
      (pairedLowL2_nonneg_of_M6 A_val Z_val hM6_nn g ha0_pos hb0_pos).trans hl2_bound,
      A_val, Z_val, R * E₅, c0I.hi.toReal, c1Hi.toReal, a0I.lo.toReal, b0I.lo.toReal,
      hA_bound, hZ_bound, hm6_bound, hc0_le, hc1_le, ha0_pos, ha0_le, hb0_pos, hb0_le,
      hl0_bound, hlh_bound, hl2_bound⟩


end IrreducibleBase

end FiniteAcq
end BerryEsseen
