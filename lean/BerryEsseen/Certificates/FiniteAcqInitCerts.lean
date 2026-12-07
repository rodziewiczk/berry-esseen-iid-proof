module

public import BerryEsseen.Certificates.FiniteAcqPairedCerts
import all BerryEsseen.Certificates.DirectSupportChecker
import all BerryEsseen.Certificates.FiveCount002InitialCerts
import all BerryEsseen.Certificates.FiveGeneralInitialCerts
import all BerryEsseen.Analysis.Floor40CentralTransfer

/-!
# Real Soundness of 4D `Box4` Conservation-Initializer Chains and Panel Exports (`FiniteAcqInitCerts`)

Proves complete real soundness for Section 3 of `BerryEsseen.Certificates.FiniteAcqDefs`:
`evalFiniteBox4DI_sound` and `checkFiniteInitChain_sound`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators Real

namespace BerryEsseen
namespace FiniteAcq

section IrreducibleInit

attribute [local irreducible]
  DInterval.add DInterval.sub DInterval.mul DInterval.mulNat DInterval.divNat
  DInterval.divPos DInterval.invPos DInterval.sq DInterval.pow DInterval.neg DInterval.sqrtChecked
  DInterval.ofURat DInterval.ofSRat DInterval.ofNat DInterval.posGuard
  SInt.ble SInt.blt SInt.max SInt.min SInt.maxZero SInt.negate SInt.absVal
  sigma10DI sqrt5DI

private theorem foldl_sint_mono {α : Type*} {g : SInt → α → SInt}
    (hg_acc : ∀ acc a, acc.toReal ≤ (g acc a).toReal) :
    ∀ (xs : List α) (init : SInt),
      init.toReal ≤ (xs.foldl g init).toReal ∧
      ∀ a ∈ xs, ∃ acc, (g acc a).toReal ≤ (xs.foldl g init).toReal
  | [], init => ⟨le_rfl, fun _ h => nomatch h⟩
  | x :: xs, init => by
    obtain ⟨hinit, hmem⟩ := foldl_sint_mono hg_acc xs (g init x)
    refine ⟨(hg_acc init x).trans hinit, fun a ha => ?_⟩
    rcases List.mem_cons.mp ha with rfl | h
    · exact ⟨init, hinit⟩
    · exact hmem a h

private theorem step_letFun_matchEvalBox {α : Type*} {v : α} {f : α → FiniteBoxEvalResult}
    {kFail kEmpty : Prop} {kOk : FiniteBoxInfo → Prop}
    (h : match f v with | .fail => kFail | .empty => kEmpty | .ok i => kOk i) :
    match (have x := v; f x) with | .fail => kFail | .empty => kEmpty | .ok i => kOk i := h

private theorem step_if_false_matchEvalBox {c : Bool} {e : FiniteBoxEvalResult}
    {kFail kEmpty : Prop} {kOk : FiniteBoxInfo → Prop}
    (hc : c = false)
    (he : match e with | .fail => kFail | .empty => kEmpty | .ok i => kOk i) :
    match (if c = true then .empty else e) with
      | .fail => kFail | .empty => kEmpty | .ok i => kOk i := by
  rw [hc]; exact he

/-- Soundness predicate for an optional input `rawIn` interval at floor `N`. -/
def RawInSound (N n : Nat) (P : ProbabilityMeasure ℝ) (H : ℝ) : Option DInterval → Prop
  | none => True
  | some rawInI => ∃ rIn : ℝ, rawInI.mem rIn ∧ rIn ≤ (2 / 5 : ℝ) * (N : ℝ) ∧
      conservationRemainder P n H (optimalConstant n) ≤ rIn

/-- Soundness predicate for an optional input `dIn` bound at floor `N`. -/
def DInSound (N n : Nat) (P : ProbabilityMeasure ℝ) : Option SInt → Prop
  | none => True
  | some dInS => (n : ℝ) * supportGapDefect P ≤ (N : ℝ) * dInS.toReal

private def DInUnwSound (P : ProbabilityMeasure ℝ) : Option SInt → Prop
  | none => True
  | some dInS => supportGapDefect P ≤ dInS.toReal

private def evalE5d (dInOpt : Option SInt) (dlowerBaseS : SInt) : Bool :=
  match dInOpt with
  | some dInS => SInt.blt dInS dlowerBaseS
  | none => false

private def GapEpValid (P : ProbabilityMeasure ℝ) (ep : GenGapEndpoints) : Prop :=
  ∃ g : BoundedSupportGap P,
    g.left < 0 ∧ 0 < g.right ∧
    0 ≤ ep.Al0S.toReal ∧ ep.Al0S.toReal ≤ -g.left ∧ -g.left ≤ ep.AuS.toReal ∧
    0 ≤ ep.Bl0S.toReal ∧ ep.Bl0S.toReal ≤ g.right ∧ g.right ≤ ep.BuS.toReal ∧
    0 ≤ ep.mqLoS.toReal ∧
    ep.mqLoS.toReal ≤ halfAbsMean P *
      (Real.sqrt (Real.sqrt 10 + 1) * (-g.left) -
        Real.sqrt (Real.sqrt 10 - 1) * g.right) ^ 2 ∧
    ep.mqLoS.toReal ≤ supportGapDefect P ∧
    0 ≤ ep.doutS.toReal ∧
    (Real.sqrt 10 - 1) * centralTPos P g.right +
      (Real.sqrt 10 + 1) * centralTNeg P (-g.left) ≤ ep.doutS.toReal

private def GapEpResSound (P : ProbabilityMeasure ℝ) : Option GenGapEpResult → Prop
  | none => True
  | some .empty => False
  | some (.ok ep) => GapEpValid P ep

private def GapEpOptSound (P : ProbabilityMeasure ℝ) : Option GenGapEndpoints → Prop
  | none => True
  | some ep => GapEpValid P ep

private def evalGapEpRes (plS puS mlS muS asl0S asu0S asl1S asu1S bsl0S bsl1S rlS guS : SInt)
    (RposI RnegI : DInterval) (dInOpt : Option SInt) : Option GenGapEpResult :=
  match dInOpt with
  | none => none
  | some dInS =>
    computeGenGapEndpointsDI plS puS mlS muS asl0S asu0S asl1S asu1S
      bsl0S bsl1S rlS guS RposI RnegI dInS

private def evalGapEpOpt (r : Option GenGapEpResult) : Option GenGapEndpoints :=
  match r with
  | some (.ok ep) => some ep
  | _ => none

private theorem step_noEmpty_matchEvalBox {r : Option GenGapEpResult}
    {e : FiniteBoxEvalResult}
    {kFail kEmpty : Prop} {kOk : FiniteBoxInfo → Prop}
    (hnot : r ≠ some GenGapEpResult.empty)
    (he : match e with | .fail => kFail | .empty => kEmpty | .ok i => kOk i) :
    match (match r with
           | some GenGapEpResult.empty => FiniteBoxEvalResult.empty
           | _ => e) with
      | .fail => kFail | .empty => kEmpty | .ok i => kOk i := by
  rcases r with _ | (_ | ep)
  · exact he
  · exact False.elim (hnot rfl)
  · exact he

private theorem step_optPair_matchEvalBox {x y : Option (SInt × SInt)} (hxy : x = y)
    {K : SInt → SInt → FiniteBoxEvalResult}
    {kEmpty : Prop} {kOk : FiniteBoxInfo → Prop}
    (h : ∀ a b, y = some (a, b) →
      match K a b with | .fail => True | .empty => kEmpty | .ok i => kOk i) :
    match (match x with
           | none => FiniteBoxEvalResult.fail
           | some (a, b) => K a b) with
      | .fail => True | .empty => kEmpty | .ok i => kOk i := by
  cases hxy
  cases hy : x with
  | none => trivial
  | some ab => exact h ab.1 ab.2 hy

private theorem step_opt_matchEvalBox {x y : Option SInt} (hxy : x = y)
    {K : SInt → FiniteBoxEvalResult}
    {kEmpty : Prop} {kOk : FiniteBoxInfo → Prop}
    (h : ∀ a, y = some a →
      match K a with | .fail => True | .empty => kEmpty | .ok i => kOk i) :
    match (match x with
           | none => FiniteBoxEvalResult.fail
           | some a => K a) with
      | .fail => True | .empty => kEmpty | .ok i => kOk i := by
  cases hxy
  cases hy : x with
  | none => trivial
  | some a => exact h a hy

private theorem step_ite_matchEvalBox {c1 c2 : Bool} (hc : c1 = c2)
    {t e : FiniteBoxEvalResult}
    {kFail kEmpty : Prop} {kOk : FiniteBoxInfo → Prop}
    (ht : c2 = true → match t with | .fail => kFail | .empty => kEmpty | .ok i => kOk i)
    (he : c2 = false → match e with | .fail => kFail | .empty => kEmpty | .ok i => kOk i) :
    match (if c1 then t else e) with
      | .fail => kFail | .empty => kEmpty | .ok i => kOk i := by
  cases hc
  cases hc1 : c1
  · exact he hc1
  · exact ht hc1

private theorem step_ok_matchEvalBox {i1 i2 : FiniteBoxInfo} (hi : i1 = i2)
    {kFail kEmpty : Prop} {kOk : FiniteBoxInfo → Prop} (h : kOk i2) :
    match FiniteBoxEvalResult.ok i1 with
    | .fail => kFail | .empty => kEmpty | .ok i => kOk i := by
  cases hi; exact h

private theorem step_pvpb_matchEvalBox {p1 p2 : SInt × SInt} (hp : p1 = p2)
    {q1 q2 : SInt × SInt × SInt × SInt} (hq : q1 = q2)
    {N : Nat} {c0Lo rlS plS puS ruS McS etacS : SInt}
    {kFail kEmpty : Prop} {kOk : FiniteBoxInfo → Prop}
    (ht : (SInt.blt p2.2 SInt.zero &&
      SInt.blt p2.1 (DInterval.mulNat N (DInterval.mul (ptFA c0Lo) (ptFA rlS))).lo) = true → kEmpty)
    (he : (SInt.blt p2.2 SInt.zero &&
      SInt.blt p2.1 (DInterval.mulNat N (DInterval.mul (ptFA c0Lo) (ptFA rlS))).lo) = false →
      kOk {
        rawHi := p2.1,
        dHi := (DInterval.mul (DInterval.ofURat ⟨15000, Nat.mul 997 N⟩) (ptFA p2.2)).hi,
        plS := plS, puS := puS, rlS := rlS, ruS := ruS,
        Al0S := q2.2.2.1, Bl0S := q2.2.2.2, McS := McS, etacS := etacS }) :
    match (let licBoundLo := (DInterval.mulNat N (DInterval.mul (ptFA c0Lo) (ptFA rlS))).lo
           if SInt.blt p1.2 SInt.zero && SInt.blt p1.1 licBoundLo then FiniteBoxEvalResult.empty
           else FiniteBoxEvalResult.ok {
             rawHi := p1.1,
             dHi := (DInterval.mul (DInterval.ofURat ⟨15000, Nat.mul 997 N⟩) (ptFA p1.2)).hi,
             plS := plS, puS := puS, rlS := rlS, ruS := ruS,
             Al0S := q1.2.2.1, Bl0S := q1.2.2.2, McS := McS, etacS := etacS }) with
    | .fail => kFail | .empty => kEmpty | .ok i => kOk i := by
  cases hp; cases hq
  dsimp only
  cases hb : (SInt.blt p1.2 SInt.zero &&
      SInt.blt p1.1 (DInterval.mulNat N (DInterval.mul (ptFA c0Lo) (ptFA rlS))).lo)
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact he hb
  · simp only [↓reduceIte]; exact ht hb

private theorem linCornerMaxSInt_sound {cI : DInterval} {klS kuS phloS uloS uhiS : SInt}
    {c : ℝ} (_hc0 : 0 ≤ c) (hc_mem : cI.mem c) (_hph0 : 0 ≤ phloS.toReal) :
    ∀ kk ∈ ({klS.toReal, kuS.toReal} : Set ℝ),
      ∀ ph ∈ ({phloS.toReal, (2 / 5 : ℝ)} : Set ℝ),
      ∀ uv ∈ ({uloS.toReal, uhiS.toReal} : Set ℝ),
        |c * kk + ph * uv| ≤ (linCornerMaxSInt cI klS kuS phloS uloS uhiS).toReal := by
  let twoFifthsI := DInterval.ofURat ⟨2, 5⟩
  have h25_mem : twoFifthsI.mem (2 / 5 : ℝ) := by
    simpa [URat.toReal] using DInterval.mem_ofURat (q := ⟨2, 5⟩) (by decide)
  let evalPt (cS kS phS uS : SInt) : SInt :=
    let tI := DInterval.add (DInterval.mul (ptFA cS) (ptFA kS)) (DInterval.mul (ptFA phS) (ptFA uS))
    SInt.max (SInt.absVal tI.lo) (SInt.absVal tI.hi)
  have heval : ∀ cS kS phS uS : SInt,
      |cS.toReal * kS.toReal + phS.toReal * uS.toReal| ≤ (evalPt cS kS phS uS).toReal := by
    intro cS kS phS uS
    dsimp only [evalPt]
    set tI := DInterval.add (DInterval.mul (ptFA cS) (ptFA kS)) (DInterval.mul (ptFA phS) (ptFA uS))
    have hm : tI.mem (cS.toReal * kS.toReal + phS.toReal * uS.toReal) :=
      DInterval.mem_add (DInterval.mem_mul (ptFA_mem cS) (ptFA_mem kS))
        (DInterval.mem_mul (ptFA_mem phS) (ptFA_mem uS))
    rw [SInt.toReal_max, SInt.toReal_absVal, SInt.toReal_absVal]
    refine abs_le.mpr ⟨?_, ?_⟩
    · linarith [neg_le_abs tI.lo.toReal, hm.1, le_max_left |tI.lo.toReal| |tI.hi.toReal|]
    · linarith [le_abs_self tI.hi.toReal, hm.2, le_max_right |tI.lo.toReal| |tI.hi.toReal|]
  have hfold_ge : ∀ (cS : SInt), cS ∈ [cI.lo, cI.hi] →
      ∀ (kS : SInt), kS ∈ [klS, kuS] →
      ∀ (phS : SInt), phS ∈ [phloS, twoFifthsI.lo, twoFifthsI.hi] →
      ∀ (uS : SInt), uS ∈ [uloS, uhiS] →
        (evalPt cS kS phS uS).toReal ≤ (linCornerMaxSInt cI klS kuS phloS uloS uhiS).toReal := by
    let cs := [cI.lo, cI.hi]
    let ks := [klS, kuS]
    let phs := [phloS, twoFifthsI.lo, twoFifthsI.hi]
    let us := [uloS, uhiS]
    let g4 (cS kS phS acc4 uS : SInt) : SInt := SInt.max acc4 (evalPt cS kS phS uS)
    let g3 (cS kS acc3 phS : SInt) : SInt := us.foldl (g4 cS kS phS) acc3
    let g2 (cS acc2 kS : SInt) : SInt := phs.foldl (g3 cS kS) acc2
    let g1 (acc1 cS : SInt) : SInt := ks.foldl (g2 cS) acc1
    have hg4 : ∀ cS kS phS acc4 uS, acc4.toReal ≤ (g4 cS kS phS acc4 uS).toReal := by
      intro cS kS phS acc4 uS; dsimp only [g4]
      rw [SInt.toReal_max acc4 (evalPt cS kS phS uS)]; exact le_max_left _ _
    have hg3 : ∀ cS kS acc3 phS, acc3.toReal ≤ (g3 cS kS acc3 phS).toReal :=
      fun cS kS acc3 phS => (foldl_sint_mono (hg4 cS kS phS) us acc3).1
    have hg2 : ∀ cS acc2 kS, acc2.toReal ≤ (g2 cS acc2 kS).toReal :=
      fun cS acc2 kS => (foldl_sint_mono (hg3 cS kS) phs acc2).1
    have hg1 : ∀ acc1 cS, acc1.toReal ≤ (g1 acc1 cS).toReal :=
      fun acc1 cS => (foldl_sint_mono (hg2 cS) ks acc1).1
    intro cS hcS kS hkS phS hphS uS huS
    change (evalPt cS kS phS uS).toReal ≤ (cs.foldl g1 SInt.zero).toReal
    obtain ⟨acc1, h1⟩ := (foldl_sint_mono hg1 cs SInt.zero).2 cS hcS
    obtain ⟨acc2, h2⟩ := (foldl_sint_mono (hg2 cS) ks acc1).2 kS hkS
    obtain ⟨acc3, h3⟩ := (foldl_sint_mono (hg3 cS kS) phs acc2).2 phS hphS
    obtain ⟨acc4, h4⟩ := (foldl_sint_mono (hg4 cS kS phS) us acc3).2 uS huS
    have h0 : (evalPt cS kS phS uS).toReal ≤ (g4 cS kS phS acc4 uS).toReal := by
      dsimp only [g4]; rw [SInt.toReal_max acc4 (evalPt cS kS phS uS)]; exact le_max_right _ _
    exact h0.trans (h4.trans (h3.trans (h2.trans h1)))
  -- Reduce `c ∈ [cI.lo, cI.hi]` and `ph = 2/5 ∈ [twoFifthsI.lo, twoFifthsI.hi]` by affine convexity:
  have haff : ∀ {α β_1 L U x M : ℝ}, x ∈ Icc L U →
      |α + β_1 * L| ≤ M → |α + β_1 * U| ≤ M → |α + β_1 * x| ≤ M := by
    intro α β_1 L U x M hx hL hU
    obtain ⟨hLl, hLu⟩ := abs_le.mp hL
    obtain ⟨hUl, hUu⟩ := abs_le.mp hU
    refine abs_le.mpr ⟨?_, ?_⟩ <;> {
      by_cases hβ1 : 0 ≤ β_1
      · nlinarith only [hβ1, hx.1, hx.2, hLl, hLu, hUl, hUu]
      · nlinarith only [hβ1, hx.1, hx.2, hLl, hLu, hUl, hUu]
    }
  intro kk hkk ph hph uv huv
  have h_for_c : ∀ cS ∈ [cI.lo, cI.hi], |cS.toReal * kk + ph * uv| ≤
      (linCornerMaxSInt cI klS kuS phloS uloS uhiS).toReal := by
    intro cS hcS
    have hkS_ex : ∃ kS ∈ [klS, kuS], kk = kS.toReal := by
      rcases hkk with rfl | hkk'
      · exact ⟨klS, by simp, rfl⟩
      · rw [mem_singleton_iff] at hkk'; exact ⟨kuS, by simp, hkk'⟩
    have huS_ex : ∃ uS ∈ [uloS, uhiS], uv = uS.toReal := by
      rcases huv with rfl | huv'
      · exact ⟨uloS, by simp, rfl⟩
      · rw [mem_singleton_iff] at huv'; exact ⟨uhiS, by simp, huv'⟩
    obtain ⟨kS, hkS, rfl⟩ := hkS_ex
    obtain ⟨uS, huS, rfl⟩ := huS_ex
    rcases hph with rfl | hph'
    · exact (heval cS kS phloS uS).trans (hfold_ge cS hcS kS hkS phloS (by simp) uS huS)
    · rw [mem_singleton_iff] at hph'; subst hph'
      have hL := (heval cS kS twoFifthsI.lo uS).trans
        (hfold_ge cS hcS kS hkS twoFifthsI.lo (by simp) uS huS)
      have hU := (heval cS kS twoFifthsI.hi uS).trans
        (hfold_ge cS hcS kS hkS twoFifthsI.hi (by simp) uS huS)
      rw [show cS.toReal * kS.toReal + twoFifthsI.lo.toReal * uS.toReal =
        cS.toReal * kS.toReal + uS.toReal * twoFifthsI.lo.toReal by ring] at hL
      rw [show cS.toReal * kS.toReal + twoFifthsI.hi.toReal * uS.toReal =
        cS.toReal * kS.toReal + uS.toReal * twoFifthsI.hi.toReal by ring] at hU
      rw [show cS.toReal * kS.toReal + (2 / 5 : ℝ) * uS.toReal =
        cS.toReal * kS.toReal + uS.toReal * (2 / 5 : ℝ) by ring]
      exact haff h25_mem hL hU
  have hL := h_for_c cI.lo (by simp)
  have hU := h_for_c cI.hi (by simp)
  rw [show cI.lo.toReal * kk + ph * uv = ph * uv + kk * cI.lo.toReal by ring] at hL
  rw [show cI.hi.toReal * kk + ph * uv = ph * uv + kk * cI.hi.toReal by ring] at hU
  rw [show c * kk + ph * uv = ph * uv + kk * c by ring]
  exact haff hc_mem hL hU

/-- Convexity of `(KF + c * A + lin(c)^2 / (4 * (c * rl + gl + qE))) - ch_aff(c)` on `[cL, cR]`
for any affine charge lower bound `ch_aff(c) = α_ch + β_ch * c`. -/
private theorem conservation_budget_two_corner_bound
    {P : ProbabilityMeasure ℝ} {n : ℕ} {H c cL cR : ℝ}
    {KF sF A_const rl gl_term q_extra kLo kHi phlo ulo uhi lin0 lin1 : ℝ}
    {α_ch β_ch bud_cap : ℝ}
    (hcL_nn : 0 ≤ cL) (hc_mem : c ∈ Icc cL cR)
    (hphlo_nn : 0 ≤ phlo)
    (hφ_mem : gaussianPDFReal 0 1 (H / Real.sqrt (n : ℝ)) ∈ Icc phlo (2 / 5))
    (hk1_mem : k1Moment P ∈ Icc kLo kHi)
    (hu_mem : supportGapOmega P ∈ Icc ulo uhi)
    (_hsF_nn : 0 ≤ sF)
    (hF_rem : |fourierRemainderE P n H| ≤ KF + sF * |H|)
    (hA_const : 3 * signedSecondMoment P * supportGapJ P / 2 +
        3 * thirdAbsoluteMoment P * supportGapJ1 P - 3 * supportGapJ2 P - kqMoment P ≤ A_const)
    (hρ_lo : rl ≤ thirdAbsoluteMoment P)
    (hgl_term : gl_term ≤ thirdSignedMoment P * gaussianPDFReal 0 1 (H / Real.sqrt (n : ℝ)) / 2)
    (hlin0 : ∀ kk ∈ ({kLo, kHi} : Set ℝ), ∀ ph ∈ ({phlo, (2 / 5 : ℝ)} : Set ℝ),
      ∀ uv ∈ ({ulo, uhi} : Set ℝ), |cL * kk + ph * uv| + sF ≤ lin0)
    (hlin1 : ∀ kk ∈ ({kLo, kHi} : Set ℝ), ∀ ph ∈ ({phlo, (2 / 5 : ℝ)} : Set ℝ),
      ∀ uv ∈ ({ulo, uhi} : Set ℝ), |cR * kk + ph * uv| + sF ≤ lin1)
    (hqb0 : 0 < cL * rl + gl_term + q_extra)
    (hqb1 : 0 < cR * rl + gl_term + q_extra)
    (hbud0 : KF + cL * A_const + lin0 ^ 2 / (4 * (cL * rl + gl_term + q_extra)) -
      (α_ch + β_ch * cL) ≤ bud_cap)
    (hbud1 : KF + cR * A_const + lin1 ^ 2 / (4 * (cR * rl + gl_term + q_extra)) -
      (α_ch + β_ch * cR) ≤ bud_cap) :
    conservationRemainder P n H c - q_extra * H ^ 2 - (α_ch + β_ch * c) ≤ bud_cap := by
  -- Express `c = (1 - θ) * cL + θ * cR`:
  have hex_θ : ∃ θ : ℝ, 0 ≤ θ ∧ 0 ≤ 1 - θ ∧ c = (1 - θ) * cL + θ * cR := by
    by_cases h_eq : cL = cR
    · refine ⟨0, le_rfl, by norm_num, ?_⟩
      have : c = cL := le_antisymm (hc_mem.2.trans_eq h_eq.symm) hc_mem.1
      linarith
    · have hlt : cL < cR := lt_of_le_of_ne (hc_mem.1.trans hc_mem.2) h_eq
      refine ⟨(c - cL) / (cR - cL),
        div_nonneg (sub_nonneg.mpr hc_mem.1) (sub_pos.mpr hlt).le, ?_, ?_⟩
      · have : (c - cL) / (cR - cL) ≤ 1 :=
          (div_le_one (sub_pos.mpr hlt)).mpr (sub_le_sub_right hc_mem.2 cL)
        linarith
      · field_simp [(sub_pos.mpr hlt).ne']; ring
  obtain ⟨θ, hθ0, h1mθ0, hc_θ⟩ := hex_θ
  set φ := gaussianPDFReal 0 1 (H / Real.sqrt (n : ℝ))
  have hc_nn : 0 ≤ c := hcL_nn.trans hc_mem.1
  set lin_θ : ℝ := (1 - θ) * lin0 + θ * lin1
  have hlin_c : |c * k1Moment P + φ * supportGapOmega P| + sF ≤ lin_θ := by
    have hc_corners : ∀ kk ∈ ({kLo, kHi} : Set ℝ), ∀ ph ∈ ({phlo, (2 / 5 : ℝ)} : Set ℝ),
        ∀ uv ∈ ({ulo, uhi} : Set ℝ), |c * kk + ph * uv| ≤ lin_θ - sF := by
      intro kk hkk ph hph uv huv
      have h0 := hlin0 kk hkk ph hph uv huv
      have h1 := hlin1 kk hkk ph hph uv huv
      have hid : c * kk + ph * uv =
          (1 - θ) * (cL * kk + ph * uv) + θ * (cR * kk + ph * uv) := by
        rw [hc_θ]; ring
      calc |c * kk + ph * uv|
          = |(1 - θ) * (cL * kk + ph * uv) + θ * (cR * kk + ph * uv)| := by rw [hid]
        _ ≤ |(1 - θ) * (cL * kk + ph * uv)| + |θ * (cR * kk + ph * uv)| := abs_add_le _ _
        _ = (1 - θ) * |cL * kk + ph * uv| + θ * |cR * kk + ph * uv| := by
            rw [abs_mul, abs_mul, abs_of_nonneg h1mθ0, abs_of_nonneg hθ0]
        _ ≤ lin_θ - sF := by
            have hsF_eq : (1 - θ) * sF + θ * sF = sF := by ring
            dsimp [lin_θ]; nlinarith only [h0, h1, hθ0, h1mθ0, hsF_eq]
    have habs := abs_linear_term_le_eight_corners hc_nn hphlo_nn hk1_mem hφ_mem hu_mem hc_corners
    linarith only [habs]
  set qb0 := cL * rl + gl_term + q_extra
  set qb1 := cR * rl + gl_term + q_extra
  set qb_θ := c * rl + gl_term + q_extra
  have hqb_eq : qb_θ = (1 - θ) * qb0 + θ * qb1 := by dsimp [qb_θ, qb0, qb1]; rw [hc_θ]; ring
  have hqb_pos : 0 < qb_θ := by
    rw [hqb_eq]
    by_cases hθ_z : θ = 0
    · subst hθ_z; linarith only [hqb0]
    · have : 0 < θ := lt_of_le_of_ne hθ0 (Ne.symm hθ_z)
      positivity
  have hrem_quad : conservationRemainder P n H c - q_extra * H ^ 2 ≤
      KF + c * A_const + lin_θ * |H| - qb_θ * |H| ^ 2 := by
    unfold conservationRemainder
    have hH_lin : H * (c * k1Moment P + φ * supportGapOmega P) ≤
        |H| * |c * k1Moment P + φ * supportGapOmega P| :=
      (le_abs_self _).trans_eq (abs_mul _ _)
    have hH2 : H ^ 2 = |H| ^ 2 := (sq_abs H).symm
    have hcurv : (c * rl + gl_term) * H ^ 2 ≤
        H ^ 2 * (c * thirdAbsoluteMoment P + thirdSignedMoment P * φ / 2) := by
      have hcρ : c * rl ≤ c * thirdAbsoluteMoment P := mul_le_mul_of_nonneg_left hρ_lo hc_nn
      have h1 : c * rl + gl_term ≤ c * thirdAbsoluteMoment P + thirdSignedMoment P * φ / 2 := by
        linarith only [hcρ, hgl_term]
      have hm := mul_le_mul_of_nonneg_left h1 (sq_nonneg H)
      linarith only [hm, mul_comm (c * rl + gl_term) (H ^ 2)]
    have hcA : c * (3 * signedSecondMoment P * supportGapJ P / 2 +
        3 * thirdAbsoluteMoment P * supportGapJ1 P - 3 * supportGapJ2 P - kqMoment P) ≤
        c * A_const := mul_le_mul_of_nonneg_left hA_const hc_nn
    have hfE : fourierRemainderE P n H ≤ KF + sF * |H| := (le_abs_self _).trans hF_rem
    have hlin_H : (|c * k1Moment P + φ * supportGapOmega P| + sF) * |H| ≤ lin_θ * |H| :=
      mul_le_mul_of_nonneg_right hlin_c (abs_nonneg H)
    dsimp [qb_θ]
    rw [← hH2]
    linarith only [hH_lin, hcurv, hcA, hfE, hlin_H,
      show |H| * |c * k1Moment P + φ * supportGapOmega P| + sF * |H| =
        (|c * k1Moment P + φ * supportGapOmega P| + sF) * |H| by ring]
  have hpeak : KF + c * A_const + lin_θ * |H| - qb_θ * |H| ^ 2 ≤
      KF + c * A_const + lin_θ ^ 2 / (4 * qb_θ) := by
    have hid : KF + c * A_const + lin_θ ^ 2 / (4 * qb_θ) -
        (KF + c * A_const + lin_θ * |H| - qb_θ * |H| ^ 2) =
        qb_θ * (|H| - lin_θ / (2 * qb_θ)) ^ 2 := by
      field_simp [hqb_pos.ne']; ring
    have hsq_nn := mul_nonneg hqb_pos.le (sq_nonneg (|H| - lin_θ / (2 * qb_θ)))
    linarith only [hid, hsq_nn]
  have hcs_quad : lin_θ ^ 2 / (4 * qb_θ) ≤
      (1 - θ) * (lin0 ^ 2 / (4 * qb0)) + θ * (lin1 ^ 2 / (4 * qb1)) := by
    rw [div_le_iff₀ (by positivity : 0 < 4 * qb_θ)]
    have hmul : ((1 - θ) * (lin0 ^ 2 / (4 * qb0)) + θ * (lin1 ^ 2 / (4 * qb1))) * (4 * qb_θ) -
        lin_θ ^ 2 =
        θ * (1 - θ) * (lin0 * qb1 - lin1 * qb0) ^ 2 / (qb0 * qb1) := by
      dsimp [lin_θ]; rw [hqb_eq]
      field_simp [hqb0.ne', hqb1.ne']
      ring
    have hnn : 0 ≤ θ * (1 - θ) * (lin0 * qb1 - lin1 * qb0) ^ 2 / (qb0 * qb1) := by positivity
    linarith only [hmul, hnn]
  have haff_eq : KF + c * A_const - (α_ch + β_ch * c) =
      (1 - θ) * (KF + cL * A_const - (α_ch + β_ch * cL)) +
        θ * (KF + cR * A_const - (α_ch + β_ch * cR)) := by
    rw [hc_θ]; ring
  have hm0 := mul_le_mul_of_nonneg_left hbud0 h1mθ0
  have hm1 := mul_le_mul_of_nonneg_left hbud1 hθ0
  linarith only [hrem_quad, hpeak, hcs_quad, haff_eq, hm0, hm1,
    show (1 - θ) * bud_cap + θ * bud_cap = bud_cap by ring]

private def evalBoxOneCorner (N : Nat) (KI : DInterval) (c40974Hi phloS rlS glTermS qExtraS : SInt)
    (kLoS kHiS uloS uhiS aS kfS sfS : SInt) (cI : DInterval) : Option (SInt × SInt) :=
  let linHi := linCornerMaxSInt cI kLoS kHiS phloS uloS uhiS
  let linTot := SInt.add linHi sfS
  let qLo := (DInterval.add (DInterval.mul (ptFA cI.lo) (ptFA rlS)) (ptFA glTermS)).lo
  let qbLo := SInt.add qLo qExtraS
  if !(SInt.blt SInt.zero qLo && SInt.blt SInt.zero qbLo) then none
  else
    let cAHi := SInt.max
      (DInterval.mul (ptFA cI.lo) (ptFA aS)).hi
      (DInterval.mul (ptFA cI.hi) (ptFA aS)).hi
    let chLo := SInt.max KI.lo
      (DInterval.mulNat N (DInterval.sub (ptFA cI.lo) (ptFA c40974Hi))).lo
    let chTermLo := (DInterval.mul (ptFA chLo) (ptFA rlS)).lo
    let valC := SInt.add (SInt.add kfS cAHi)
      (DInterval.divPos (DInterval.sq (ptFA linTot))
        (DInterval.mulNat 4 (ptFA qLo))).hi
    let budC := SInt.sub
      (SInt.add (SInt.add kfS cAHi)
        (DInterval.divPos (DInterval.sq (ptFA linTot))
          (DInterval.mulNat 4 (ptFA qbLo))).hi)
      chTermLo
    some (valC, budC)

private def evalBoxAllCorners (N : Nat) (KI splitI : DInterval)
    (c40974Hi c0Lo ccapS phloS rlS glTermS qExtraS : SInt)
    (kLoS kHiS uloS uhiS aS kfS sfS : SInt) : Option (SInt × SInt) :=
  let oneC := evalBoxOneCorner N KI c40974Hi phloS rlS glTermS qExtraS kLoS kHiS uloS uhiS aS kfS sfS
  match oneC (ptFA c0Lo), oneC (ptFA ccapS) with
  | some (v0, b0), some (v1, b1) =>
    if SInt.blt c0Lo splitI.hi && SInt.blt splitI.lo ccapS then
      match oneC splitI with
      | some (vs, bs) =>
        some (SInt.max (SInt.max v0 v1) vs, SInt.max (SInt.max b0 b1) bs)
      | none => none
    else
      some (SInt.max v0 v1, SInt.max b0 b1)
  | _, _ => none

private theorem evalBoxAllCorners_sound
    {P : ProbabilityMeasure ℝ} {N n : Nat} {H : ℝ}
    {KI : DInterval} {c0Lo ccapS phloS rlS glTermS qExtraS kLoS kHiS uloS uhiS AS kfS sfS pv pb : SInt}
    (hN25 : 5 ≤ N) (hNn : N ≤ n)
    (hc_ce : esseenConstant ≤ optimalConstant n)
    (hc0_pos : 0 < c0Lo.toReal) (hc_lo : c0Lo.toReal ≤ optimalConstant n)
    (hc_le_ccap : optimalConstant n ≤ ccapS.toReal)
    (hK_lo_nn : 0 ≤ KI.lo.toReal)
    (hK_lo_exc : KI.lo.toReal ≤ (n : ℝ) * (optimalConstant n - esseenConstant))
    (hrl_pos : 0 < rlS.toReal) (hρ_lo : rlS.toReal ≤ thirdAbsoluteMoment P)
    (hphlo_nn : 0 ≤ phloS.toReal)
    (hφ_mem : gaussianPDFReal 0 1 (H / Real.sqrt (n : ℝ)) ∈ Icc phloS.toReal (2 / 5))
    (hk1_mem : k1Moment P ∈ Icc kLoS.toReal kHiS.toReal)
    (hu_mem : supportGapOmega P ∈ Icc uloS.toReal uhiS.toReal)
    (hAS_bound : 3 * signedSecondMoment P * supportGapJ P / 2 +
        3 * thirdAbsoluteMoment P * supportGapJ1 P - 3 * supportGapJ2 P - kqMoment P ≤ AS.toReal)
    (hgl_term : glTermS.toReal ≤ thirdSignedMoment P * gaussianPDFReal 0 1 (H / Real.sqrt (n : ℝ)) / 2)
    (hsf_nn : 0 ≤ sfS.toReal)
    (hf_pair : |fourierRemainderE P n H| ≤ kfS.toReal + sfS.toReal * |H|)
    (hevA : evalBoxAllCorners N KI
      (DInterval.add (ptFA (DInterval.ofURat ⟨40974, 100000⟩).hi) (DInterval.divNat (ptFA KI.lo) N))
      (DInterval.ofURat ⟨40974, 100000⟩).hi c0Lo ccapS phloS rlS glTermS qExtraS
      kLoS kHiS uloS uhiS AS kfS sfS = some (pv, pb)) :
    conservationRemainder P n H (optimalConstant n) ≤ pv.toReal ∧
    ∃ α_ch β_ch : ℝ,
      α_ch + β_ch * optimalConstant n ≤
        (n : ℝ) * (optimalConstant n - esseenConstant) * thirdAbsoluteMoment P ∧
      conservationRemainder P n H (optimalConstant n) -
        qExtraS.toReal * H ^ 2 - (α_ch + β_ch * optimalConstant n) ≤ pb.toReal := by
  have hNR_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hNn_real : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hNn
  have hnR_pos : (0 : ℝ) < (n : ℝ) := hNR_pos.trans_le hNn_real
  set c40974Hi := (DInterval.ofURat ⟨40974, 100000⟩).hi
  set splitI := DInterval.add (ptFA c40974Hi) (DInterval.divNat (ptFA KI.lo) N)
  let evalOneCorner := evalBoxOneCorner N KI c40974Hi phloS rlS glTermS qExtraS kLoS kHiS uloS uhiS AS kfS sfS
  have hone_props : ∀ {cI : DInterval} {c_pt : ℝ} {vc bc : SInt},
      0 ≤ c_pt → cI.mem c_pt →
      evalOneCorner cI = some (vc, bc) →
      let linTot := SInt.add (linCornerMaxSInt cI kLoS kHiS phloS uloS uhiS) sfS
      (∀ kk ∈ ({kLoS.toReal, kHiS.toReal} : Set ℝ),
        ∀ ph ∈ ({phloS.toReal, (2 / 5 : ℝ)} : Set ℝ),
        ∀ uv ∈ ({uloS.toReal, uhiS.toReal} : Set ℝ),
          |c_pt * kk + ph * uv| + sfS.toReal ≤ linTot.toReal) ∧
      0 < c_pt * rlS.toReal + glTermS.toReal ∧
      0 < c_pt * rlS.toReal + glTermS.toReal + qExtraS.toReal ∧
      kfS.toReal + c_pt * AS.toReal +
        linTot.toReal ^ 2 / (4 * (c_pt * rlS.toReal + glTermS.toReal)) ≤ vc.toReal ∧
      (∀ ch_pt : ℝ,
        KI.lo.toReal * rlS.toReal ≤ ch_pt ∧
        (N : ℝ) * (cI.lo.toReal - c40974Hi.toReal) * rlS.toReal ≤ ch_pt →
        kfS.toReal + c_pt * AS.toReal +
          linTot.toReal ^ 2 / (4 * (c_pt * rlS.toReal + glTermS.toReal + qExtraS.toReal)) -
            ch_pt ≤ bc.toReal) := by
    intro cI c_pt vc bc hc_nn hc_m he1
    dsimp only [evalOneCorner, evalBoxOneCorner] at he1
    obtain ⟨hq_ok, he1⟩ := guard_none_eq_some he1
    rw [Bool.and_eq_true] at hq_ok
    injection he1 with hp_eq
    rcases Prod.mk.inj hp_eq with ⟨rfl, rfl⟩
    set linHi := linCornerMaxSInt cI kLoS kHiS phloS uloS uhiS
    set linTot := SInt.add linHi sfS
    set qLo := (DInterval.add (DInterval.mul (ptFA cI.lo) (ptFA rlS)) (ptFA glTermS)).lo
    set qbLo := SInt.add qLo qExtraS
    have hqLo_pos := sint_blt_zero hq_ok.1
    have hqbLo_pos := sint_blt_zero hq_ok.2
    have hqLo_le : qLo.toReal ≤ c_pt * rlS.toReal + glTermS.toReal := by
      have hm := (DInterval.mem_add (DInterval.mem_mul (ptFA_mem cI.lo) (ptFA_mem rlS))
        (ptFA_mem glTermS)).1
      have hm1 := mul_le_mul_of_nonneg_right hc_m.1 hrl_pos.le
      linarith only [hm, hm1]
    have hqbLo_le : qbLo.toReal ≤ c_pt * rlS.toReal + glTermS.toReal + qExtraS.toReal := by
      dsimp [qbLo]; rw [SInt.toReal_add]; linarith only [hqLo_le]
    have hcA_ge : c_pt * AS.toReal ≤
        (SInt.max (DInterval.mul (ptFA cI.lo) (ptFA AS)).hi
          (DInterval.mul (ptFA cI.hi) (ptFA AS)).hi).toReal := by
      rw [SInt.toReal_max]
      have h1 := (DInterval.mem_mul (ptFA_mem cI.lo) (ptFA_mem AS)).2
      have h2 := (DInterval.mem_mul (ptFA_mem cI.hi) (ptFA_mem AS)).2
      by_cases hAS0 : 0 ≤ AS.toReal
      · exact (mul_le_mul_of_nonneg_right hc_m.2 hAS0).trans (h2.trans (le_max_right _ _))
      · exact (mul_le_mul_of_nonpos_right hc_m.1 (not_le.mp hAS0).le).trans
          (h1.trans (le_max_left _ _))
    have h4q_pg := posGuard_mulNat_pt (by decide : 1 ≤ 4) hqLo_pos
    have h4qb_pg := posGuard_mulNat_pt (by decide : 1 ≤ 4) hqbLo_pos
    have h4q_mem : (DInterval.mulNat 4 (ptFA qLo)).mem (4 * qLo.toReal) := by
      have h := DInterval.mem_mulNat 4 (ptFA_mem qLo)
      rw [Nat.cast_ofNat] at h; exact h
    have h4qb_mem : (DInterval.mulNat 4 (ptFA qbLo)).mem (4 * qbLo.toReal) := by
      have h := DInterval.mem_mulNat 4 (ptFA_mem qbLo)
      rw [Nat.cast_ofNat] at h; exact h
    have hdiv_q := (DInterval.mem_divPos h4q_pg (DInterval.mem_sq (ptFA_mem linTot)) h4q_mem).2
    have hdiv_qb := (DInterval.mem_divPos h4qb_pg (DInterval.mem_sq (ptFA_mem linTot)) h4qb_mem).2
    have hq_mono : linTot.toReal ^ 2 / (4 * (c_pt * rlS.toReal + glTermS.toReal)) ≤
        (DInterval.divPos (DInterval.sq (ptFA linTot)) (DInterval.mulNat 4 (ptFA qLo))).hi.toReal :=
      (div_le_div_of_nonneg_left (sq_nonneg _)
        (mul_pos (by norm_num : (0 : ℝ) < 4) hqLo_pos)
        (by linarith only [hqLo_le])).trans hdiv_q
    have hqb_mono : linTot.toReal ^ 2 / (4 * (c_pt * rlS.toReal + glTermS.toReal + qExtraS.toReal)) ≤
        (DInterval.divPos (DInterval.sq (ptFA linTot)) (DInterval.mulNat 4 (ptFA qbLo))).hi.toReal :=
      (div_le_div_of_nonneg_left (sq_nonneg _)
        (mul_pos (by norm_num : (0 : ℝ) < 4) hqbLo_pos)
        (by linarith only [hqbLo_le])).trans hdiv_qb
    refine ⟨?_, hqLo_pos.trans_le hqLo_le, hqbLo_pos.trans_le hqbLo_le, ?_, ?_⟩
    · intro kk hkk ph hph uv huv
      dsimp [linTot]; rw [SInt.toReal_add]
      linarith only [linCornerMaxSInt_sound hc_nn hc_m hphlo_nn kk hkk ph hph uv huv]
    · simp -zetaDelta only [SInt.toReal_add]
      linarith only [hcA_ge, hq_mono]
    · intro ch_pt ⟨hchK, hchN⟩
      set chLo := SInt.max KI.lo
        (DInterval.mulNat N (DInterval.sub (ptFA cI.lo) (ptFA c40974Hi))).lo
      have hchLo_le : chLo.toReal * rlS.toReal ≤ ch_pt := by
        dsimp [chLo]; rw [SInt.toReal_max]
        have hsubN := (DInterval.mem_mulNat N
          (DInterval.mem_sub (ptFA_mem cI.lo) (ptFA_mem c40974Hi))).1
        have hmN := (mul_le_mul_of_nonneg_right hsubN hrl_pos.le).trans hchN
        by_cases hcmp : KI.lo.toReal ≤
            (DInterval.mulNat N (DInterval.sub (ptFA cI.lo) (ptFA c40974Hi))).lo.toReal
        · rwa [max_eq_right hcmp]
        · rwa [max_eq_left (not_le.mp hcmp).le]
      have hchTerm_le : (DInterval.mul (ptFA chLo) (ptFA rlS)).lo.toReal ≤ ch_pt :=
        (DInterval.mem_mul (ptFA_mem chLo) (ptFA_mem rlS)).1.trans hchLo_le
      simp -zetaDelta only [SInt.toReal_sub, SInt.toReal_add]
      linarith only [hcA_ge, hqb_mono, hchTerm_le]
  change evalBoxAllCorners N KI splitI c40974Hi c0Lo ccapS phloS rlS glTermS qExtraS
    kLoS kHiS uloS uhiS AS kfS sfS = some (pv, pb) at hevA
  unfold evalBoxAllCorners at hevA
  change (match evalOneCorner (ptFA c0Lo), evalOneCorner (ptFA ccapS) with
          | some (v0, b0), some (v1, b1) =>
            if SInt.blt c0Lo splitI.hi && SInt.blt splitI.lo ccapS then
              match evalOneCorner splitI with
              | some (vs, bs) =>
                some (SInt.max (SInt.max v0 v1) vs, SInt.max (SInt.max b0 b1) bs)
              | none => none
            else
              some (SInt.max v0 v1, SInt.max b0 b1)
          | _, _ => none) = some (pv, pb) at hevA
  cases he0 : evalOneCorner (ptFA c0Lo) with
  | none => rw [he0] at hevA; cases hevA
  | some vb0 =>
  cases he1 : evalOneCorner (ptFA ccapS) with
  | none => rw [he0, he1] at hevA; cases hevA
  | some vb1 =>
    rcases vb0 with ⟨v0, b0⟩; rcases vb1 with ⟨v1, b1⟩
    rw [he0, he1] at hevA
    have hp0 := hone_props hc0_pos.le (ptFA_mem c0Lo) he0
    have hp1 := hone_props (hc0_pos.le.trans (hc_lo.trans hc_le_ccap)) (ptFA_mem ccapS) he1
    rw [show (ptFA c0Lo).lo = c0Lo from rfl] at hp0
    rw [show (ptFA ccapS).lo = ccapS from rfl] at hp1
    have hraw_both := (conservationRemainder_and_abs_H_two_corner_bounds (q_extra := 0)
      hc0_pos.le ⟨hc_lo, hc_le_ccap⟩ hphlo_nn hφ_mem hk1_mem hu_mem
      hsf_nn hf_pair hAS_bound hρ_lo hgl_term hp0.1 hp1.1).1
    set c_split := c40974Hi.toReal + KI.lo.toReal / (N : ℝ)
    have hsplit_mem : splitI.mem c_split :=
      DInterval.mem_add (ptFA_mem c40974Hi)
        (DInterval.mem_divNat (ptFA_mem KI.lo) (by omega : 1 ≤ N))
    have hc40974_gt_ce : esseenConstant < c40974Hi.toReal :=
      certConstCE_upper.trans_le mem_40974_uratG.2
    have hcsplit_pos : 0 ≤ c_split := by
      dsimp [c_split]
      have : 0 < c40974Hi.toReal := esseenConstant_pos.trans hc40974_gt_ce
      positivity
    have haff_K_valid : KI.lo.toReal * rlS.toReal + 0 * optimalConstant n ≤
        (n : ℝ) * (optimalConstant n - esseenConstant) * thirdAbsoluteMoment P := by
      rw [zero_mul, add_zero]
      exact mul_le_mul hK_lo_exc hρ_lo hrl_pos.le
        (mul_nonneg hnR_pos.le (sub_nonneg.mpr hc_ce))
    have haff_N_valid : c_split ≤ optimalConstant n →
        (-((N : ℝ) * c40974Hi.toReal * rlS.toReal)) +
          ((N : ℝ) * rlS.toReal) * optimalConstant n ≤
        (n : ℝ) * (optimalConstant n - esseenConstant) * thirdAbsoluteMoment P := by
      intro hcs_le_C
      have hC_ge : c40974Hi.toReal ≤ optimalConstant n := by
        dsimp [c_split] at hcs_le_C
        have hKdiv0 : 0 ≤ KI.lo.toReal / (N : ℝ) := by positivity
        linarith only [hcs_le_C, hKdiv0]
      have h1 : (N : ℝ) * (optimalConstant n - c40974Hi.toReal) ≤
          (n : ℝ) * (optimalConstant n - esseenConstant) :=
        (mul_le_mul_of_nonneg_right hNn_real (sub_nonneg.mpr hC_ge)).trans
          (mul_le_mul_of_nonneg_left (by linarith only [hc40974_gt_ce]) hnR_pos.le)
      have h2 := mul_le_mul h1 hρ_lo hrl_pos.le
        (mul_nonneg hnR_pos.le (sub_nonneg.mpr hc_ce))
      linarith only [h2]
    have hsplit_id : (N : ℝ) * (c_split - c40974Hi.toReal) = KI.lo.toReal := by
      dsimp [c_split]; field_simp [hNR_pos.ne']; ring
    have hKrl_nn : 0 ≤ KI.lo.toReal * rlS.toReal := mul_nonneg hK_lo_nn hrl_pos.le
    have hN_mul_le : ∀ {x y : ℝ}, x ≤ y →
        (N : ℝ) * (x - c40974Hi.toReal) * rlS.toReal ≤ (N : ℝ) * (y - c40974Hi.toReal) * rlS.toReal :=
      fun hxy => mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (sub_le_sub_right hxy _) hNR_pos.le) hrl_pos.le
    by_cases hsp_in : (SInt.blt c0Lo splitI.hi && SInt.blt splitI.lo ccapS) = true
    · simp -zetaDelta only [hsp_in, ↓reduceIte] at hevA
      cases hes : evalOneCorner splitI with
      | none => rw [hes] at hevA; cases hevA
      | some vbs =>
        rcases vbs with ⟨vs, bs⟩
        rw [hes] at hevA
        injection hevA with hpvpb
        rcases Prod.mk.inj hpvpb with ⟨rfl, rfl⟩
        have hraw_pv : conservationRemainder P n H (optimalConstant n) ≤
            (SInt.max (SInt.max v0 v1) vs).toReal := by
          rw [SInt.toReal_max, SInt.toReal_max]
          exact (hraw_both (max v0.toReal v1.toReal) hp0.2.1 hp1.2.1
            (hp0.2.2.2.1.trans (le_max_left _ _))
            (hp1.2.2.2.1.trans (le_max_right _ _))).trans (le_max_left _ _)
        refine ⟨hraw_pv, ?_⟩
        have hps := hone_props hcsplit_pos hsplit_mem hes
        rcases le_total (optimalConstant n) c_split with hC_le_sp | hsp_le_C
        · refine ⟨KI.lo.toReal * rlS.toReal, 0, haff_K_valid, ?_⟩
          rw [SInt.toReal_max, SInt.toReal_max]
          rcases le_or_gt ccapS.toReal c_split with hccap_sp | hsp_ccap
          · have hc0_sp : c0Lo.toReal ≤ c_split := hc_lo.trans hC_le_sp
            have hb0_ok := hp0.2.2.2.2 (KI.lo.toReal * rlS.toReal + 0 * c0Lo.toReal)
              ⟨by linarith only [hKrl_nn], by rw [zero_mul, add_zero, ← hsplit_id]; exact hN_mul_le hc0_sp⟩
            have hb1_ok := hp1.2.2.2.2 (KI.lo.toReal * rlS.toReal + 0 * ccapS.toReal)
              ⟨by linarith only [hKrl_nn], by rw [zero_mul, add_zero, ← hsplit_id]; exact hN_mul_le hccap_sp⟩
            exact (conservation_budget_two_corner_bound hc0_pos.le ⟨hc_lo, hc_le_ccap⟩
              hphlo_nn hφ_mem hk1_mem hu_mem hsf_nn hf_pair hAS_bound hρ_lo hgl_term
              hp0.1 hp1.1 hp0.2.2.1 hp1.2.2.1
              (hb0_ok.trans (le_max_left _ _))
              (hb1_ok.trans (le_max_right _ _))).trans (le_max_left _ _)
          · have hc0_sp : c0Lo.toReal ≤ c_split := hc_lo.trans hC_le_sp
            have hb0_ok := hp0.2.2.2.2 (KI.lo.toReal * rlS.toReal + 0 * c0Lo.toReal)
              ⟨by linarith only [hKrl_nn], by rw [zero_mul, add_zero, ← hsplit_id]; exact hN_mul_le hc0_sp⟩
            have hbs_ok := hps.2.2.2.2 (KI.lo.toReal * rlS.toReal + 0 * c_split)
              ⟨by linarith only [hKrl_nn], by rw [zero_mul, add_zero, ← hsplit_id]; exact hN_mul_le hsplit_mem.1⟩
            exact conservation_budget_two_corner_bound hc0_pos.le ⟨hc_lo, hC_le_sp⟩
              hphlo_nn hφ_mem hk1_mem hu_mem hsf_nn hf_pair hAS_bound hρ_lo hgl_term
              hp0.1 hps.1 hp0.2.2.1 hps.2.2.1
              (hb0_ok.trans ((le_max_left _ _).trans (le_max_left _ _)))
              (hbs_ok.trans (le_max_right _ _))
        · refine ⟨-((N : ℝ) * c40974Hi.toReal * rlS.toReal),
            (N : ℝ) * rlS.toReal, haff_N_valid hsp_le_C, ?_⟩
          rw [SInt.toReal_max, SInt.toReal_max]
          rcases le_or_gt c_split c0Lo.toReal with hsp_c0 | hc0_sp
          · have hccap_sp : c_split ≤ ccapS.toReal := hsp_le_C.trans hc_le_ccap
            have hb0_ok := hp0.2.2.2.2
              (-((N : ℝ) * c40974Hi.toReal * rlS.toReal) + ((N : ℝ) * rlS.toReal) * c0Lo.toReal)
              ⟨by rw [← hsplit_id]; linarith only [hN_mul_le hsp_c0,
                show (N : ℝ) * (c0Lo.toReal - c40974Hi.toReal) * rlS.toReal =
                  -((N : ℝ) * c40974Hi.toReal * rlS.toReal) + ((N : ℝ) * rlS.toReal) * c0Lo.toReal by ring],
               by linarith only [show (N : ℝ) * (c0Lo.toReal - c40974Hi.toReal) * rlS.toReal =
                  -((N : ℝ) * c40974Hi.toReal * rlS.toReal) + ((N : ℝ) * rlS.toReal) * c0Lo.toReal by ring]⟩
            have hb1_ok := hp1.2.2.2.2
              (-((N : ℝ) * c40974Hi.toReal * rlS.toReal) + ((N : ℝ) * rlS.toReal) * ccapS.toReal)
              ⟨by rw [← hsplit_id]; linarith only [hN_mul_le hccap_sp,
                show (N : ℝ) * (ccapS.toReal - c40974Hi.toReal) * rlS.toReal =
                  -((N : ℝ) * c40974Hi.toReal * rlS.toReal) + ((N : ℝ) * rlS.toReal) * ccapS.toReal by ring],
               by linarith only [show (N : ℝ) * (ccapS.toReal - c40974Hi.toReal) * rlS.toReal =
                  -((N : ℝ) * c40974Hi.toReal * rlS.toReal) + ((N : ℝ) * rlS.toReal) * ccapS.toReal by ring]⟩
            exact (conservation_budget_two_corner_bound hc0_pos.le ⟨hc_lo, hc_le_ccap⟩
              hphlo_nn hφ_mem hk1_mem hu_mem hsf_nn hf_pair hAS_bound hρ_lo hgl_term
              hp0.1 hp1.1 hp0.2.2.1 hp1.2.2.1
              (hb0_ok.trans (le_max_left _ _))
              (hb1_ok.trans (le_max_right _ _))).trans (le_max_left _ _)
          · have hccap_sp : c_split ≤ ccapS.toReal := hsp_le_C.trans hc_le_ccap
            have hbs_ok := hps.2.2.2.2
              (-((N : ℝ) * c40974Hi.toReal * rlS.toReal) + ((N : ℝ) * rlS.toReal) * c_split)
              ⟨by rw [← hsplit_id]; linarith only [show (N : ℝ) * (c_split - c40974Hi.toReal) * rlS.toReal =
                  -((N : ℝ) * c40974Hi.toReal * rlS.toReal) + ((N : ℝ) * rlS.toReal) * c_split by ring],
               by linarith only [hN_mul_le hsplit_mem.1,
                show (N : ℝ) * (c_split - c40974Hi.toReal) * rlS.toReal =
                  -((N : ℝ) * c40974Hi.toReal * rlS.toReal) + ((N : ℝ) * rlS.toReal) * c_split by ring]⟩
            have hb1_ok := hp1.2.2.2.2
              (-((N : ℝ) * c40974Hi.toReal * rlS.toReal) + ((N : ℝ) * rlS.toReal) * ccapS.toReal)
              ⟨by rw [← hsplit_id]; linarith only [hN_mul_le hccap_sp,
                show (N : ℝ) * (ccapS.toReal - c40974Hi.toReal) * rlS.toReal =
                  -((N : ℝ) * c40974Hi.toReal * rlS.toReal) + ((N : ℝ) * rlS.toReal) * ccapS.toReal by ring],
               by linarith only [show (N : ℝ) * (ccapS.toReal - c40974Hi.toReal) * rlS.toReal =
                  -((N : ℝ) * c40974Hi.toReal * rlS.toReal) + ((N : ℝ) * rlS.toReal) * ccapS.toReal by ring]⟩
            exact conservation_budget_two_corner_bound hcsplit_pos ⟨hsp_le_C, hc_le_ccap⟩
              hphlo_nn hφ_mem hk1_mem hu_mem hsf_nn hf_pair hAS_bound hρ_lo hgl_term
              hps.1 hp1.1 hps.2.2.1 hp1.2.2.1
              (hbs_ok.trans (le_max_right _ _))
              (hb1_ok.trans ((le_max_right _ _).trans (le_max_left _ _)))
    · simp -zetaDelta only [hsp_in, Bool.false_eq_true, ↓reduceIte] at hevA
      injection hevA with hpvpb
      rcases Prod.mk.inj hpvpb with ⟨rfl, rfl⟩
      have hraw_pv : conservationRemainder P n H (optimalConstant n) ≤
          (SInt.max v0 v1).toReal := by
        rw [SInt.toReal_max]
        exact hraw_both (max v0.toReal v1.toReal) hp0.2.1 hp1.2.1
          (hp0.2.2.2.1.trans (le_max_left _ _))
          (hp1.2.2.2.1.trans (le_max_right _ _))
      refine ⟨hraw_pv, ?_⟩
      have hout_sp : c_split ≤ c0Lo.toReal ∨ ccapS.toReal ≤ c_split := by
        by_contra hboth
        push Not at hboth
        have hb1 : SInt.blt c0Lo splitI.hi = true :=
          (SInt.blt_iff_toReal_lt _ _).mpr (hboth.1.trans_le hsplit_mem.2)
        have hb2 : SInt.blt splitI.lo ccapS = true :=
          (SInt.blt_iff_toReal_lt _ _).mpr (hsplit_mem.1.trans_lt hboth.2)
        simp [hb1, hb2] at hsp_in
      rw [SInt.toReal_max]
      rcases hout_sp with hsp_c0 | hccap_sp
      · have hsp_C : c_split ≤ optimalConstant n := hsp_c0.trans hc_lo
        have hsp_ccap : c_split ≤ ccapS.toReal := hsp_C.trans hc_le_ccap
        refine ⟨-((N : ℝ) * c40974Hi.toReal * rlS.toReal),
          (N : ℝ) * rlS.toReal, haff_N_valid hsp_C, ?_⟩
        have hb0_ok := hp0.2.2.2.2
          (-((N : ℝ) * c40974Hi.toReal * rlS.toReal) + ((N : ℝ) * rlS.toReal) * c0Lo.toReal)
          ⟨by rw [← hsplit_id]; linarith only [hN_mul_le hsp_c0,
            show (N : ℝ) * (c0Lo.toReal - c40974Hi.toReal) * rlS.toReal =
              -((N : ℝ) * c40974Hi.toReal * rlS.toReal) + ((N : ℝ) * rlS.toReal) * c0Lo.toReal by ring],
           by linarith only [show (N : ℝ) * (c0Lo.toReal - c40974Hi.toReal) * rlS.toReal =
              -((N : ℝ) * c40974Hi.toReal * rlS.toReal) + ((N : ℝ) * rlS.toReal) * c0Lo.toReal by ring]⟩
        have hb1_ok := hp1.2.2.2.2
          (-((N : ℝ) * c40974Hi.toReal * rlS.toReal) + ((N : ℝ) * rlS.toReal) * ccapS.toReal)
          ⟨by rw [← hsplit_id]; linarith only [hN_mul_le hsp_ccap,
            show (N : ℝ) * (ccapS.toReal - c40974Hi.toReal) * rlS.toReal =
              -((N : ℝ) * c40974Hi.toReal * rlS.toReal) + ((N : ℝ) * rlS.toReal) * ccapS.toReal by ring],
           by linarith only [show (N : ℝ) * (ccapS.toReal - c40974Hi.toReal) * rlS.toReal =
              -((N : ℝ) * c40974Hi.toReal * rlS.toReal) + ((N : ℝ) * rlS.toReal) * ccapS.toReal by ring]⟩
        exact conservation_budget_two_corner_bound hc0_pos.le ⟨hc_lo, hc_le_ccap⟩
          hphlo_nn hφ_mem hk1_mem hu_mem hsf_nn hf_pair hAS_bound hρ_lo hgl_term
          hp0.1 hp1.1 hp0.2.2.1 hp1.2.2.1
          (hb0_ok.trans (le_max_left _ _))
          (hb1_ok.trans (le_max_right _ _))
      · refine ⟨KI.lo.toReal * rlS.toReal, 0, haff_K_valid, ?_⟩
        have hc0_sp : c0Lo.toReal ≤ c_split := hc_lo.trans (hc_le_ccap.trans hccap_sp)
        have hb0_ok := hp0.2.2.2.2 (KI.lo.toReal * rlS.toReal + 0 * c0Lo.toReal)
          ⟨by linarith only [hKrl_nn], by rw [zero_mul, add_zero, ← hsplit_id]; exact hN_mul_le hc0_sp⟩
        have hb1_ok := hp1.2.2.2.2 (KI.lo.toReal * rlS.toReal + 0 * ccapS.toReal)
          ⟨by linarith only [hKrl_nn], by rw [zero_mul, add_zero, ← hsplit_id]; exact hN_mul_le hccap_sp⟩
        exact conservation_budget_two_corner_bound hc0_pos.le ⟨hc_lo, hc_le_ccap⟩
          hphlo_nn hφ_mem hk1_mem hu_mem hsf_nn hf_pair hAS_bound hρ_lo hgl_term
          hp0.1 hp1.1 hp0.2.2.1 hp1.2.2.1
          (hb0_ok.trans (le_max_left _ _))
          (hb1_ok.trans (le_max_right _ _))

set_option maxHeartbeats 2400000 in
/-- Soundness of `evalFiniteBox4DIWithHCap` on an attaining maximizer `(P, H)` at `n ≥ N`. -/
theorem evalFiniteBox4DIWithHCap_sound
    {N n : Nat} {KI RnegI RposI RmaxI : DInterval} {c0Lo capHi : SInt}
    {rawInOpt : Option DInterval} {dInOpt hcCapSOpt : Option SInt} {box : Box4}
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hNn : N ≤ n) {H : ℝ}
    (hatt : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n)
    (hc_ce : esseenConstant ≤ optimalConstant n)
    {K rNegTrue rPosTrue : ℝ}
    (hK_mem : KI.mem K)
    (hK_exc : K ≤ (n : ℝ) * (optimalConstant n - esseenConstant))
    (hc_lo : c0Lo.toReal ≤ optimalConstant n)
    (hc_hi : optimalConstant n ≤ capHi.toReal)
    (hRneg_mem : RnegI.mem rNegTrue) (hRpos_mem : RposI.mem rPosTrue)
    (hRmax_mem : RmaxI.mem (max rNegTrue rPosTrue))
    (hsupp : ∀ᵐ x ∂(P : Measure ℝ), x ∈ Icc (-rNegTrue) rPosTrue)
    (hraw_in : RawInSound N n P H rawInOpt)
    (hd_in : DInSound N n P dInOpt)
    (hhc_cap : HcCapSSound P n hcCapSOpt)
    (hmem : box.mem (thirdAbsoluteMoment P) (signedSecondMoment P)
      (thirdSignedMoment P) (halfAbsMean P)) :
    match evalFiniteBox4DIWithHCap N KI RnegI RposI RmaxI c0Lo capHi rawInOpt dInOpt hcCapSOpt box with
    | .fail => True
    | .empty => False
    | .ok info =>
      conservationRemainder P n H (optimalConstant n) ≤ info.rawHi.toReal ∧
      (info.rawHi.toReal ≤ (2 / 5 : ℝ) * (N : ℝ) →
        (n : ℝ) * supportGapDefect P ≤ (N : ℝ) * info.dHi.toReal) ∧
      (P : Measure ℝ).real (Ioi 0) ∈ Icc info.plS.toReal info.puS.toReal ∧
      thirdAbsoluteMoment P ∈ Icc info.rlS.toReal info.ruS.toReal ∧
      fourthMoment P ≤ info.McS.toReal ∧
      fifthAbsoluteMoment P ≤ info.etacS.toReal ∧
      (0 < info.Al0S.toReal ∨ 0 < info.Bl0S.toReal →
        ∃ g : BoundedSupportGap P, g.left < 0 ∧ 0 < g.right ∧
          info.Al0S.toReal ≤ -g.left ∧ info.Bl0S.toReal ≤ g.right) := by
  unfold evalFiniteBox4DIWithHCap
  by_cases hg0 : (Nat.ble 5 N && box.valid && RnegI.posGuard && RposI.posGuard && RmaxI.posGuard &&
      KI.nonnegGuard && SInt.blt SInt.zero c0Lo && SInt.ble (DInterval.ofNat 1).lo RmaxI.lo) = true
  · simp only [hg0, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    simp only [Bool.and_eq_true] at hg0
    rcases hg0 with ⟨⟨⟨⟨⟨⟨⟨hN25_b, hbv⟩, hRn_pg⟩, hRp_pg⟩, hRm_pg⟩, hK_nng⟩, hc0_pos_b⟩, _⟩
    have hN25 : 5 ≤ N := Nat.le_of_ble_eq_true hN25_b
    have hn_pos : 0 < n := by omega
    have hNR_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hNn_real : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hNn
    have hnR_pos : (0 : ℝ) < (n : ℝ) := hNR_pos.trans_le hNn_real
    have hrNeg_pos : 0 < rNegTrue := ((DInterval.posGuard_iff RnegI).mp hRn_pg).trans_le hRneg_mem.1
    have hrPos_pos : 0 < rPosTrue := ((DInterval.posGuard_iff RposI).mp hRp_pg).trans_le hRpos_mem.1
    have hsupp_sym : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ max rNegTrue rPosTrue :=
      ae_abs_le_max_of_ae_mem_Icc hsupp
    have h4 := integrable_fourth_of_ae_abs_le hsupp_sym
    have h5 := integrable_abs_pow_of_ae_abs_le hsupp_sym 5
    have hK_lo_nn : 0 ≤ KI.lo.toReal := sint_ble_zero hK_nng
    have hK_lo_exc : KI.lo.toReal ≤ (n : ℝ) * (optimalConstant n - esseenConstant) :=
      hK_mem.1.trans hK_exc
    have hc0_pos : 0 < c0Lo.toReal := sint_blt_zero hc0_pos_b
    -- Extract cell moment intervals:
    have hbv_u := hbv; unfold Box4.valid at hbv_u
    simp only [Bool.and_eq_true] at hbv_u
    rcases hbv_u with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hrl_v, hru_v⟩, hbl_v⟩, hbu_v⟩, hgl_v⟩, hgu_v⟩, hml_v⟩, hmu_v⟩,
      _⟩, _⟩, _⟩, _⟩
    rcases hmem with ⟨hρ0, hβ0, hγ0, hm0_raw⟩
    set oneI := DInterval.ofNat 1
    set halfI := DInterval.ofURat ⟨1, 2⟩
    set rlS := (DInterval.ofURat box.rl).lo
    set ruS := (DInterval.ofURat box.ru).hi
    set blS := (DInterval.ofSRat box.bl).lo
    set buS := (DInterval.ofSRat box.bu).hi
    set glS := (DInterval.ofSRat box.gl).lo
    set guS := (DInterval.ofSRat box.gu).hi
    set ml0S := (DInterval.ofURat box.ml).lo
    set muS := (DInterval.ofURat box.mu).hi
    have hρ : thirdAbsoluteMoment P ∈ Icc rlS.toReal ruS.toReal :=
      ⟨(DInterval.mem_ofURat hrl_v).1.trans hρ0.1, hρ0.2.trans (DInterval.mem_ofURat hru_v).2⟩
    have hβ : signedSecondMoment P ∈ Icc blS.toReal buS.toReal :=
      ⟨(DInterval.mem_ofSRat hbl_v).1.trans hβ0.1, hβ0.2.trans (DInterval.mem_ofSRat hbu_v).2⟩
    have hγ : thirdSignedMoment P ∈ Icc glS.toReal guS.toReal :=
      ⟨(DInterval.mem_ofSRat hgl_v).1.trans hγ0.1, hγ0.2.trans (DInterval.mem_ofSRat hgu_v).2⟩
    have hm0 : halfAbsMean P ∈ Icc ml0S.toReal muS.toReal :=
      ⟨(DInterval.mem_ofURat hml_v).1.trans hm0_raw.1, hm0_raw.2.trans (DInterval.mem_ofURat hmu_v).2⟩
    by_cases hg1 : (SInt.ble oneI.lo rlS && SInt.ble rlS ruS && SInt.ble blS buS &&
        SInt.ble glS guS && SInt.blt SInt.zero ml0S && SInt.ble ml0S muS) = true
    · simp only [hg1, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      simp only [Bool.and_eq_true] at hg1
      rcases hg1 with ⟨⟨⟨⟨⟨hrl1_b, _⟩, _⟩, _⟩, hml0_pos_b⟩, _⟩
      have hrl_ge1 : 1 ≤ rlS.toReal := by
        have hble := (SInt.ble_iff_toReal_le _ _).mp hrl1_b
        rwa [DInterval.toReal_ofNat_lo, Nat.cast_one] at hble
      have hrl_pos : 0 < rlS.toReal := by linarith
      set asl0S := (DInterval.divNat (DInterval.add oneI (ptFA blS)) 2).lo
      set asu0S := (DInterval.divNat (DInterval.add oneI (ptFA buS)) 2).hi
      set asl1S := (DInterval.divNat (DInterval.sub oneI (ptFA buS)) 2).lo
      set asu1S := (DInterval.divNat (DInterval.sub oneI (ptFA blS)) 2).hi
      set bsl0S := (DInterval.divNat (DInterval.add (ptFA rlS) (ptFA glS)) 2).lo
      set bsu0S := (DInterval.divNat (DInterval.add (ptFA ruS) (ptFA guS)) 2).hi
      set bsl1S := (DInterval.divNat (DInterval.sub (ptFA rlS) (ptFA guS)) 2).lo
      set bsu1S := (DInterval.divNat (DInterval.sub (ptFA ruS) (ptFA glS)) 2).hi
      set bminS := SInt.maxZero (SInt.max blS (SInt.negate buS))
      have ha0 : posSecondMoment P ∈ Icc asl0S.toReal asu0S.toReal := by
        rw [posSecondMoment_eq hP]
        have hl := (DInterval.mem_divNat (DInterval.mem_add mem_one_natG (ptFA_mem blS)) (by decide : 1 ≤ 2)).1
        have hu := (DInterval.mem_divNat (DInterval.mem_add mem_one_natG (ptFA_mem buS)) (by decide : 1 ≤ 2)).2
        push_cast at hl hu; exact ⟨by linarith [hβ.1], by linarith [hβ.2]⟩
      have ha1 : negSecondMoment P ∈ Icc asl1S.toReal asu1S.toReal := by
        rw [negSecondMoment_eq hP]
        have hl := (DInterval.mem_divNat (DInterval.mem_sub mem_one_natG (ptFA_mem buS)) (by decide : 1 ≤ 2)).1
        have hu := (DInterval.mem_divNat (DInterval.mem_sub mem_one_natG (ptFA_mem blS)) (by decide : 1 ≤ 2)).2
        push_cast at hl hu; exact ⟨by linarith [hβ.2], by linarith [hβ.1]⟩
      have hb0 : posThirdMoment P ∈ Icc bsl0S.toReal bsu0S.toReal := by
        have heq : posThirdMoment P = (thirdAbsoluteMoment P + thirdSignedMoment P) / 2 := by
          linarith [posThirdMoment_add_negThirdMoment hP, posThirdMoment_sub_negThirdMoment hP]
        rw [heq]
        have hl := (DInterval.mem_divNat (DInterval.mem_add (ptFA_mem rlS) (ptFA_mem glS)) (by decide : 1 ≤ 2)).1
        have hu := (DInterval.mem_divNat (DInterval.mem_add (ptFA_mem ruS) (ptFA_mem guS)) (by decide : 1 ≤ 2)).2
        push_cast at hl hu; exact ⟨by linarith [hρ.1, hγ.1], by linarith [hρ.2, hγ.2]⟩
      have hb1 : negThirdMoment P ∈ Icc bsl1S.toReal bsu1S.toReal := by
        have heq : negThirdMoment P = (thirdAbsoluteMoment P - thirdSignedMoment P) / 2 := by
          linarith [posThirdMoment_add_negThirdMoment hP, posThirdMoment_sub_negThirdMoment hP]
        rw [heq]
        have hl := (DInterval.mem_divNat (DInterval.mem_sub (ptFA_mem rlS) (ptFA_mem guS)) (by decide : 1 ≤ 2)).1
        have hu := (DInterval.mem_divNat (DInterval.mem_sub (ptFA_mem ruS) (ptFA_mem glS)) (by decide : 1 ≤ 2)).2
        push_cast at hl hu; exact ⟨by linarith [hρ.1, hγ.2], by linarith [hρ.2, hγ.1]⟩
      have hbmin_nn : 0 ≤ bminS.toReal := by
        dsimp [bminS]; rw [SInt.toReal_maxZero]; exact le_max_left 0 _
      have hbmin_sq : bminS.toReal ^ 2 ≤ signedSecondMoment P ^ 2 := by
        have hle_abs : bminS.toReal ≤ |signedSecondMoment P| := by
          dsimp [bminS]; rw [SInt.toReal_maxZero, SInt.toReal_max, SInt.toReal_negate]
          exact max_le (abs_nonneg _) (max_le (hβ.1.trans (le_abs_self _))
            ((neg_le_neg hβ.2).trans (neg_le_abs _)))
        have h1 := pow_le_pow_left₀ hbmin_nn hle_abs 2; rwa [sq_abs] at h1
      -- Emptiness check on `bsu0S, bsu1S, ruS`:
      by_cases hbsu_emp : (SInt.ble bsu0S SInt.zero || SInt.ble bsu1S SInt.zero || SInt.ble ruS SInt.zero) = true
      · simp only [hbsu_emp, ↓reduceIte]
        simp only [Bool.or_eq_true] at hbsu_emp
        rcases hbsu_emp with (hc | hc) | hc
        · have hle := (SInt.ble_iff_toReal_le _ _).mp hc; rw [SInt.toReal_zero] at hle
          linarith only [hle, hb0.2, hP.pos_and_neg_thirdMoment_pos.1]
        · have hle := (SInt.ble_iff_toReal_le _ _).mp hc; rw [SInt.toReal_zero] at hle
          linarith only [hle, hb1.2, hP.pos_and_neg_thirdMoment_pos.2]
        · have hle := (SInt.ble_iff_toReal_le _ _).mp hc; rw [SInt.toReal_zero] at hle
          linarith only [hle, hρ.2, hP.thirdAbsoluteMoment_pos]
      · simp only [hbsu_emp, Bool.false_eq_true, ↓reduceIte]
        have hbsu0_pos : 0 < bsu0S.toReal := lt_of_lt_of_le hP.pos_and_neg_thirdMoment_pos.1 hb0.2
        have hbsu1_pos : 0 < bsu1S.toReal := lt_of_lt_of_le hP.pos_and_neg_thirdMoment_pos.2 hb1.2
        have hru_pos : 0 < ruS.toReal := lt_of_lt_of_le hP.thirdAbsoluteMoment_pos hρ.2
        set mlRho := (DInterval.divPos (DInterval.add oneI (DInterval.sq (ptFA bminS)))
          (DInterval.mulNat 2 (ptFA ruS))).lo
        set mlA0 := if SInt.ble SInt.zero asl0S then
          (DInterval.divPos (DInterval.sq (ptFA asl0S)) (ptFA bsu0S)).lo else SInt.zero
        set mlA1 := if SInt.ble SInt.zero asl1S then
          (DInterval.divPos (DInterval.sq (ptFA asl1S)) (ptFA bsu1S)).lo else SInt.zero
        set mlS := SInt.max (SInt.max ml0S mlRho) (SInt.max mlA0 mlA1)
        have hm : halfAbsMean P ∈ Icc mlS.toReal muS.toReal :=
          ⟨gen_box_tightened_ml_sound hP hru_pos hρ.2 hbmin_sq hm0.1 ha0.1 ha1.1
            hbsu0_pos hb0.2 hbsu1_pos hb1.2, hm0.2⟩
        have hml_pos : 0 < mlS.toReal := by
          dsimp [mlS]; rw [SInt.toReal_max, SInt.toReal_max]
          exact lt_of_lt_of_le (sint_blt_zero hml0_pos_b) ((le_max_left _ _).trans (le_max_left _ _))
        by_cases hmu_lt : SInt.blt muS mlS = true
        · simp only [hmu_lt, ↓reduceIte]
          linarith only [(SInt.blt_iff_toReal_lt _ _).mp hmu_lt, hm.1, hm.2]
        · simp only [hmu_lt, Bool.false_eq_true, ↓reduceIte]
          -- E1 & E2 emptiness checks:
          set m2Lo := (DInterval.sq (ptFA mlS)).lo
          set e1 := SInt.blt (DInterval.mul (ptFA oneI.hi) (ptFA asu0S)).hi m2Lo ||
            SInt.blt (DInterval.mul (DInterval.sub oneI (ptFA SInt.zero)) (ptFA asu1S)).hi m2Lo ||
            SInt.blt (DInterval.divNat (DInterval.sub oneI (DInterval.sq (ptFA bminS))) 4).hi m2Lo
          set e2Pos := SInt.ble SInt.zero asl0S &&
            SInt.blt (DInterval.mul (ptFA muS) (ptFA bsu0S)).hi (DInterval.sq (ptFA asl0S)).lo
          set e2Neg := SInt.ble SInt.zero asl1S &&
            SInt.blt (DInterval.mul (ptFA muS) (ptFA bsu1S)).hi (DInterval.sq (ptFA asl1S)).lo
          set e2Cs := SInt.blt (DInterval.mulNat 2 (DInterval.mul (ptFA muS) (ptFA ruS))).hi
            (DInterval.add oneI (DInterval.sq (ptFA bminS))).lo
          set e2CubPos := SInt.ble SInt.zero asl0S &&
            SInt.blt (DInterval.mul (ptFA oneI.hi) (DInterval.sq (ptFA bsu0S))).hi
              (DInterval.pow (ptFA asl0S) 3).lo
          set e2CubNeg := SInt.ble SInt.zero asl1S &&
            SInt.blt (DInterval.mul (DInterval.sub oneI (ptFA SInt.zero)) (DInterval.sq (ptFA bsu1S))).hi
              (DInterval.pow (ptFA asl1S) 3).lo
          by_cases he12 : (e1 || e2Pos || e2Neg || e2Cs || e2CubPos || e2CubNeg) = true
          · simp only [he12, ↓reduceIte]
            have hp_le1 : (P : Measure ℝ).real (Ioi 0) ≤ oneI.hi.toReal :=
              measureReal_le_one.trans mem_one_natG.2
            have hq_le1 : (P : Measure ℝ).real (Iio 0) ≤ (DInterval.sub oneI (ptFA SInt.zero)).hi.toReal := by
              have hm1 := (DInterval.mem_sub mem_one_natG (ptFA_mem SInt.zero)).2
              rw [SInt.toReal_zero, sub_zero] at hm1
              exact measureReal_le_one.trans hm1
            have hm2_ge : m2Lo.toReal ≤ halfAbsMean P ^ 2 :=
              (DInterval.mem_sq (ptFA_mem mlS)).1.trans (pow_le_pow_left₀ hml_pos.le hm.1 2)
            simp only [e2Pos, e2Neg, e2Cs, e2CubPos, e2CubNeg, Bool.or_eq_true, Bool.and_eq_true] at he12
            rcases he12 with ((((he1_c | ⟨ha_nn, hlt_b⟩) | ⟨ha_nn, hlt_b⟩) | hlt_b) |
                ⟨ha_nn, hlt_b⟩) | ⟨ha_nn, hlt_b⟩
            · simp only [e1, Bool.or_eq_true] at he1_c
              rcases he1_c with (hcp | hcq) | hcb
              · have hlt := (SInt.blt_iff_toReal_lt _ _).mp hcp
                have hhi := (DInterval.mem_mul (ptFA_mem oneI.hi) (ptFA_mem asu0S)).2
                have hmul := mul_le_mul hp_le1 ha0.2 hP.pos_and_neg_secondMoment_pos.1.le
                  (by linarith [mem_one_natG.2])
                linarith only [hlt, hm2_ge, hhi, hP.halfAbsMean_sq_le_pos_prob_mul_second, hmul]
              · have hlt := (SInt.blt_iff_toReal_lt _ _).mp hcq
                have hhi := (DInterval.mem_mul
                  (show (DInterval.sub oneI (ptFA SInt.zero)).mem (1 - SInt.zero.toReal) from
                    DInterval.mem_sub mem_one_natG (ptFA_mem SInt.zero)) (ptFA_mem asu1S)).2
                rw [SInt.toReal_zero, sub_zero] at hhi
                have hmul : (P : Measure ℝ).real (Iio 0) * negSecondMoment P ≤ 1 * asu1S.toReal :=
                  mul_le_mul measureReal_le_one ha1.2 hP.pos_and_neg_secondMoment_pos.2.le zero_le_one
                linarith only [hlt, hm2_ge, hhi, hP.halfAbsMean_sq_le_neg_prob_mul_second, hmul]
              · have hlt := (SInt.blt_iff_toReal_lt _ _).mp hcb
                have hhi := (DInterval.mem_divNat
                  (DInterval.mem_sub mem_one_natG (DInterval.mem_sq (ptFA_mem bminS))) (by decide : 1 ≤ 4)).2
                push_cast at hhi
                linarith only [hlt, hm2_ge, hhi, hP.four_mul_halfAbsMean_sq_le.1, hbmin_sq]
            · have hlt := (SInt.blt_iff_toReal_lt _ _).mp hlt_b
              have hlo := (DInterval.mem_sq (ptFA_mem asl0S)).1.trans
                (pow_le_pow_left₀ (sint_ble_zero ha_nn) ha0.1 2)
              have hhi := (DInterval.mem_mul (ptFA_mem muS) (ptFA_mem bsu0S)).2
              have hmul := mul_le_mul hm.2 hb0.2 hP.pos_and_neg_thirdMoment_pos.1.le
                (hP.halfAbsMean_pos.le.trans hm.2)
              linarith only [hlt, hlo, hhi, hP.posSecondMoment_sq_le, hmul]
            · have hlt := (SInt.blt_iff_toReal_lt _ _).mp hlt_b
              have hlo := (DInterval.mem_sq (ptFA_mem asl1S)).1.trans
                (pow_le_pow_left₀ (sint_ble_zero ha_nn) ha1.1 2)
              have hhi := (DInterval.mem_mul (ptFA_mem muS) (ptFA_mem bsu1S)).2
              have hmul := mul_le_mul hm.2 hb1.2 hP.pos_and_neg_thirdMoment_pos.2.le
                (hP.halfAbsMean_pos.le.trans hm.2)
              linarith only [hlt, hlo, hhi, hP.negSecondMoment_sq_le, hmul]
            · have hlt := (SInt.blt_iff_toReal_lt _ _).mp hlt_b
              have hlo := (DInterval.mem_add mem_one_natG (DInterval.mem_sq (ptFA_mem bminS))).1
              have hhi := (DInterval.mem_mulNat 2 (DInterval.mem_mul (ptFA_mem muS) (ptFA_mem ruS))).2
              push_cast at hhi
              have hge := (le_max_left _ _).trans hP.halfAbsMean_ge_max
              have h1b : 1 + signedSecondMoment P ^ 2 ≤ 2 * (halfAbsMean P * thirdAbsoluteMoment P) := by
                have h1b' := (div_le_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2)
                  hP.thirdAbsoluteMoment_pos)).mp hge
                linarith only [h1b']
              have hmul := mul_le_mul hm.2 hρ.2 hP.thirdAbsoluteMoment_pos.le
                (hP.halfAbsMean_pos.le.trans hm.2)
              linarith only [hlt, hlo, hhi, h1b, hbmin_sq, hmul]
            · have hlt := (SInt.blt_iff_toReal_lt _ _).mp hlt_b
              have ha_pos := hP.pos_and_neg_secondMoment_pos.1
              have hbp_pos := hP.pos_and_neg_thirdMoment_pos.1
              have hm2 : halfAbsMean P ^ 2 ≤ oneI.hi.toReal * posSecondMoment P :=
                hP.halfAbsMean_sq_le_pos_prob_mul_second.trans
                  (mul_le_mul_of_nonneg_right hp_le1 ha_pos.le)
              have ha4 : posSecondMoment P ^ 4 ≤ halfAbsMean P ^ 2 * posThirdMoment P ^ 2 := by
                have hp2 := pow_le_pow_left₀ (sq_nonneg _) hP.posSecondMoment_sq_le 2
                linarith only [hp2, show (posSecondMoment P ^ 2) ^ 2 = posSecondMoment P ^ 4 by ring,
                  show (halfAbsMean P * posThirdMoment P) ^ 2 = halfAbsMean P ^ 2 * posThirdMoment P ^ 2 by ring]
              have ha3 : posSecondMoment P ^ 3 ≤ oneI.hi.toReal * posThirdMoment P ^ 2 :=
                le_of_mul_le_mul_left (a := posSecondMoment P)
                  (by linarith only [ha4, mul_le_mul_of_nonneg_right hm2 (sq_nonneg (posThirdMoment P)),
                    show posSecondMoment P * posSecondMoment P ^ 3 = posSecondMoment P ^ 4 by ring,
                    show posSecondMoment P * (oneI.hi.toReal * posThirdMoment P ^ 2) =
                      (oneI.hi.toReal * posSecondMoment P) * posThirdMoment P ^ 2 by ring]) ha_pos
              have hlo := (DInterval.mem_pow (ptFA_mem asl0S) 3).1.trans
                (pow_le_pow_left₀ (sint_ble_zero ha_nn) ha0.1 3)
              have hhi := (DInterval.mem_mul (ptFA_mem oneI.hi) (DInterval.mem_sq (ptFA_mem bsu0S))).2
              have hrhs_le := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hbp_pos.le hb0.2 2)
                (by linarith [mem_one_natG.2] : 0 ≤ oneI.hi.toReal)
              linarith only [hlt, hlo, hhi, ha3, hrhs_le]
            · have hlt := (SInt.blt_iff_toReal_lt _ _).mp hlt_b
              have han_pos := hP.pos_and_neg_secondMoment_pos.2
              have hbn_pos := hP.pos_and_neg_thirdMoment_pos.2
              have hm2 : halfAbsMean P ^ 2 ≤ 1 * negSecondMoment P :=
                hP.halfAbsMean_sq_le_neg_prob_mul_second.trans
                  (mul_le_mul_of_nonneg_right measureReal_le_one han_pos.le)
              have han4 : negSecondMoment P ^ 4 ≤ halfAbsMean P ^ 2 * negThirdMoment P ^ 2 := by
                have hp2 := pow_le_pow_left₀ (sq_nonneg _) hP.negSecondMoment_sq_le 2
                linarith only [hp2, show (negSecondMoment P ^ 2) ^ 2 = negSecondMoment P ^ 4 by ring,
                  show (halfAbsMean P * negThirdMoment P) ^ 2 = halfAbsMean P ^ 2 * negThirdMoment P ^ 2 by ring]
              have han3 : negSecondMoment P ^ 3 ≤ 1 * negThirdMoment P ^ 2 :=
                le_of_mul_le_mul_left (a := negSecondMoment P)
                  (by linarith only [han4, mul_le_mul_of_nonneg_right hm2 (sq_nonneg (negThirdMoment P)),
                    show negSecondMoment P * negSecondMoment P ^ 3 = negSecondMoment P ^ 4 by ring,
                    show negSecondMoment P * (1 * negThirdMoment P ^ 2) =
                      (1 * negSecondMoment P) * negThirdMoment P ^ 2 by ring]) han_pos
              have hlo := (DInterval.mem_pow (ptFA_mem asl1S) 3).1.trans
                (pow_le_pow_left₀ (sint_ble_zero ha_nn) ha1.1 3)
              have hhi := (DInterval.mem_mul
                (show (DInterval.sub oneI (ptFA SInt.zero)).mem (1 : ℝ) by
                  simpa [SInt.toReal_zero] using DInterval.mem_sub mem_one_natG (ptFA_mem SInt.zero))
                (DInterval.mem_sq (ptFA_mem bsu1S))).2
              have hrhs_le := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hbn_pos.le hb1.2 2) zero_le_one
              linarith only [hlt, hlo, hhi, han3, hrhs_le]
          · simp only [he12, Bool.false_eq_true, ↓reduceIte]
            -- E3 Hankel diagonals & `plS, puS`:
            set DU0I := DInterval.sub (DInterval.mul RposI (ptFA asu0S)) (ptFA bsl0S)
            set DU1I := DInterval.sub (DInterval.mul RnegI (ptFA asu1S)) (ptFA bsl1S)
            set denm0I := DInterval.sub (DInterval.mul RposI (ptFA muS)) (ptFA asl0S)
            set denm1I := DInterval.sub (DInterval.mul RnegI (ptFA muS)) (ptFA asl1S)
            have hp_pos_supp : ∀ᵐ x ∂(P : Measure ℝ), 0 < x → x ≤ rPosTrue := by
              filter_upwards [hsupp] with x hx _; exact hx.2
            have hn_neg_supp : ∀ᵐ x ∂(P : Measure ℝ), x < 0 → -x ≤ rNegTrue := by
              filter_upwards [hsupp] with x hx _; linarith only [hx.1]
            have hhk0 := hP.pos_hankel_cell_bounds hp_pos_supp hm.1 hm.2 ha0.1 ha0.2 hb0.1 hb0.2
            have hhk1 := hP.neg_hankel_cell_bounds hn_neg_supp hm.1 hm.2 ha1.1 ha1.2 hb1.1 hb1.2
            by_cases he3 : (SInt.blt DU0I.hi SInt.zero || SInt.blt DU1I.hi SInt.zero ||
                SInt.blt denm0I.hi SInt.zero || SInt.blt denm1I.hi SInt.zero) = true
            · simp only [he3, ↓reduceIte]
              simp only [Bool.or_eq_true] at he3
              rcases he3 with ((hc | hc) | hc) | hc
              · linarith only [sint_blt_neg hc,
                  (DInterval.mem_sub (DInterval.mem_mul hRpos_mem (ptFA_mem asu0S)) (ptFA_mem bsl0S)).2, hhk0.2.1]
              · linarith only [sint_blt_neg hc,
                  (DInterval.mem_sub (DInterval.mem_mul hRneg_mem (ptFA_mem asu1S)) (ptFA_mem bsl1S)).2, hhk1.2.1]
              · linarith only [sint_blt_neg hc,
                  (DInterval.mem_sub (DInterval.mem_mul hRpos_mem (ptFA_mem muS)) (ptFA_mem asl0S)).2, hhk0.2.2.1]
              · linarith only [sint_blt_neg hc,
                  (DInterval.mem_sub (DInterval.mem_mul hRneg_mem (ptFA_mem muS)) (ptFA_mem asl1S)).2, hhk1.2.2.1]
            · simp only [he3, Bool.false_eq_true, ↓reduceIte]
              by_cases hhk_pos : (SInt.blt SInt.zero DU0I.hi && SInt.blt SInt.zero DU1I.hi &&
                  SInt.blt SInt.zero asu0S && SInt.blt SInt.zero asu1S &&
                  SInt.blt SInt.zero denm0I.hi && SInt.blt SInt.zero denm1I.hi) = true
              · simp only [hhk_pos, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                simp only [Bool.and_eq_true] at hhk_pos
                rcases hhk_pos with ⟨⟨⟨⟨⟨hDU0_b, hDU1_b⟩, hasu0_b⟩, hasu1_b⟩, hdm0_b⟩, hdm1_b⟩
                set denHk0 := DInterval.mul RposI (ptFA DU0I.hi)
                set denHk1 := DInterval.mul RnegI (ptFA DU1I.hi)
                by_cases hdenHk_ok : (denHk0.posGuard && denHk1.posGuard) = true
                · simp only [hdenHk_ok, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                  rw [Bool.and_eq_true] at hdenHk_ok
                  set plCs := (DInterval.divPos (DInterval.sq (ptFA mlS)) (ptFA asu0S)).lo
                  set numHk0 := SInt.maxZero (DInterval.sub (DInterval.mul RposI (ptFA mlS)) (ptFA asu0S)).lo
                  set plHk := (DInterval.add (DInterval.divPos (ptFA mlS) RposI)
                    (DInterval.divPos (DInterval.sq (ptFA numHk0)) denHk0)).lo
                  set plS := SInt.max SInt.zero (SInt.max plCs plHk)
                  set qlCs := (DInterval.divPos (DInterval.sq (ptFA mlS)) (ptFA asu1S)).lo
                  set numHk1 := SInt.maxZero (DInterval.sub (DInterval.mul RnegI (ptFA mlS)) (ptFA asu1S)).lo
                  set qlHk := (DInterval.add (DInterval.divPos (ptFA mlS) RnegI)
                    (DInterval.divPos (DInterval.sq (ptFA numHk1)) denHk1)).lo
                  set puS := SInt.min oneI.hi (DInterval.sub oneI (ptFA (SInt.max qlCs qlHk))).hi
                  have hpb : (P : Measure ℝ).real (Ioi 0) ∈ Icc plS.toReal puS.toReal := by
                    have hasu0_pos := sint_blt_zero hasu0_b
                    have hasu1_pos := sint_blt_zero hasu1_b
                    have hDU0_pos := sint_blt_zero hDU0_b
                    have hDU1_pos := sint_blt_zero hDU1_b
                    have hasu0_pg : (ptFA asu0S).posGuard = true := (DInterval.posGuard_iff _).mpr hasu0_pos
                    have hasu1_pg : (ptFA asu1S).posGuard = true := (DInterval.posGuard_iff _).mpr hasu1_pos
                    have hpl_cs : plCs.toReal ≤ (P : Measure ℝ).real (Ioi 0) := by
                      have hm_div := (DInterval.mem_divPos hasu0_pg (DInterval.mem_sq (ptFA_mem mlS)) (ptFA_mem asu0S)).1
                      refine hm_div.trans ((div_le_iff₀ hasu0_pos).mpr ?_)
                      have h1 := pow_le_pow_left₀ hml_pos.le hm.1 2
                      have h2 := hP.halfAbsMean_sq_le_pos_prob_mul_second
                      have h3 := mul_le_mul_of_nonneg_left ha0.2 (measureReal_nonneg (μ := (P : Measure ℝ)) (s := Ioi 0))
                      linarith only [h1, h2, h3]
                    have hpl_hk : plHk.toReal ≤ (P : Measure ℝ).real (Ioi 0) := by
                      have hp_hk := hhk0.2.2.2.2.1 DU0I.hi.toReal hDU0_pos
                        (DInterval.mem_sub (DInterval.mem_mul hRpos_mem (ptFA_mem asu0S)) (ptFA_mem bsl0S)).2
                      have hnum_le : numHk0.toReal ≤ max 0 (rPosTrue * mlS.toReal - asu0S.toReal) := by
                        dsimp [numHk0]; rw [SInt.toReal_maxZero]
                        exact max_le_max le_rfl
                          (DInterval.mem_sub (DInterval.mem_mul hRpos_mem (ptFA_mem mlS)) (ptFA_mem asu0S)).1
                      have hsq_le := pow_le_pow_left₀
                        (by dsimp [numHk0]; rw [SInt.toReal_maxZero]; exact le_max_left 0 _) hnum_le 2
                      have hterm := (DInterval.mem_add
                        (DInterval.mem_divPos hRp_pg (ptFA_mem mlS) hRpos_mem)
                        (DInterval.mem_divPos hdenHk_ok.1 (DInterval.mem_sq (ptFA_mem numHk0))
                          (DInterval.mem_mul hRpos_mem (ptFA_mem DU0I.hi)))).1
                      have hq_le := div_le_div_of_nonneg_right hsq_le (mul_pos hrPos_pos hDU0_pos).le
                      linarith only [hterm, hq_le, hp_hk]
                    have hql_cs : qlCs.toReal ≤ (P : Measure ℝ).real (Iio 0) := by
                      have hm_div := (DInterval.mem_divPos hasu1_pg (DInterval.mem_sq (ptFA_mem mlS)) (ptFA_mem asu1S)).1
                      refine hm_div.trans ((div_le_iff₀ hasu1_pos).mpr ?_)
                      have h1 := pow_le_pow_left₀ hml_pos.le hm.1 2
                      have h2 := hP.halfAbsMean_sq_le_neg_prob_mul_second
                      have h3 := mul_le_mul_of_nonneg_left ha1.2 (measureReal_nonneg (μ := (P : Measure ℝ)) (s := Iio 0))
                      linarith only [h1, h2, h3]
                    have hql_hk : qlHk.toReal ≤ (P : Measure ℝ).real (Iio 0) := by
                      have hq_hk := hhk1.2.2.2.2.1 DU1I.hi.toReal hDU1_pos
                        (DInterval.mem_sub (DInterval.mem_mul hRneg_mem (ptFA_mem asu1S)) (ptFA_mem bsl1S)).2
                      have hnum_le : numHk1.toReal ≤ max 0 (rNegTrue * mlS.toReal - asu1S.toReal) := by
                        dsimp [numHk1]; rw [SInt.toReal_maxZero]
                        exact max_le_max le_rfl
                          (DInterval.mem_sub (DInterval.mem_mul hRneg_mem (ptFA_mem mlS)) (ptFA_mem asu1S)).1
                      have hsq_le := pow_le_pow_left₀
                        (by dsimp [numHk1]; rw [SInt.toReal_maxZero]; exact le_max_left 0 _) hnum_le 2
                      have hterm := (DInterval.mem_add
                        (DInterval.mem_divPos hRn_pg (ptFA_mem mlS) hRneg_mem)
                        (DInterval.mem_divPos hdenHk_ok.2 (DInterval.mem_sq (ptFA_mem numHk1))
                          (DInterval.mem_mul hRneg_mem (ptFA_mem DU1I.hi)))).1
                      have hq_le := div_le_div_of_nonneg_right hsq_le (mul_pos hrNeg_pos hDU1_pos).le
                      linarith only [hterm, hq_le, hq_hk]
                    have hp_add_q : (P : Measure ℝ).real (Ioi 0) + (P : Measure ℝ).real (Iio 0) ≤ 1 := by
                      have hmono : (P : Measure ℝ).real (Iio 0) ≤ (P : Measure ℝ).real (Ioi 0)ᶜ :=
                        measureReal_mono fun _ hx => not_lt.mpr (le_of_lt hx)
                      have hcompl : (P : Measure ℝ).real (Ioi 0)ᶜ = 1 - (P : Measure ℝ).real (Ioi 0) := by
                        rw [measureReal_compl measurableSet_Ioi, probReal_univ]
                      linarith only [hmono, hcompl]
                    refine ⟨?_, ?_⟩
                    · dsimp [plS]; rw [SInt.toReal_max, SInt.toReal_max, SInt.toReal_zero]
                      exact max_le measureReal_nonneg (max_le hpl_cs hpl_hk)
                    · dsimp [puS]; rw [SInt.toReal_min]
                      refine le_min (measureReal_le_one.trans mem_one_natG.2) ?_
                      have hsub := (DInterval.mem_sub mem_one_natG (ptFA_mem (SInt.max qlCs qlHk))).2
                      rw [SInt.toReal_max] at hsub
                      have hql_max := max_le hql_cs hql_hk
                      linarith only [hp_add_q, hql_max, hsub]
                  by_cases hpu_lt_pl : SInt.blt puS plS = true
                  · simp only [hpu_lt_pl, ↓reduceIte]
                    linarith only [hpb.1, hpb.2, (SInt.blt_iff_toReal_lt _ _).mp hpu_lt_pl]
                  · simp only [hpu_lt_pl, Bool.false_eq_true, ↓reduceIte]
                    by_cases hplpu_open : (SInt.blt SInt.zero plS && SInt.blt puS oneI.lo) = true
                    · simp only [hplpu_open, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                      rw [Bool.and_eq_true] at hplpu_open
                      have hpl_pos := sint_blt_zero hplpu_open.1
                      have hpu_lt1 : puS.toReal < 1 :=
                        ((SInt.blt_iff_toReal_lt _ _).mp hplpu_open.2).trans_le mem_one_natG.1
                      set dlowerBaseS := SInt.maxZero
                        (DInterval.sub (DInterval.sub (DInterval.mul (ptFA sigma10DI.lo) (ptFA rlS)) (ptFA guS))
                          (DInterval.mulNat 6 (ptFA muS))).lo
                      have hdlower_base_nn : 0 ≤ dlowerBaseS.toReal := by
                        dsimp [dlowerBaseS]; rw [SInt.toReal_maxZero]; exact le_max_left 0 _
                      have hdlower_base_le : dlowerBaseS.toReal ≤ supportGapDefect P := by
                        dsimp [dlowerBaseS]; rw [SInt.toReal_maxZero]
                        refine max_le hP.supportGapDefect_nonneg ?_
                        have hlo := (DInterval.mem_sub
                          (DInterval.mem_sub (DInterval.mem_mul (ptFA_mem sigma10DI.lo) (ptFA_mem rlS))
                            (ptFA_mem guS))
                          (DInterval.mem_mulNat 6 (ptFA_mem muS))).1
                        push_cast at hlo
                        have h1 := mul_le_mul mem_sigma10DI.1 hρ.1 hrl_pos.le (Real.sqrt_nonneg 10)
                        linarith only [hlo, h1, hγ.2, hm.2, hP.supportGapDefect_ge_compulsory]
                      have hd_in_unw : DInUnwSound P dInOpt := by
                        cases dInOpt with
                        | none => trivial
                        | some dInS =>
                          have hND : (N : ℝ) * supportGapDefect P ≤ (n : ℝ) * supportGapDefect P :=
                            mul_le_mul_of_nonneg_right hNn_real hP.supportGapDefect_nonneg
                          exact le_of_mul_le_mul_left (hND.trans hd_in) hNR_pos
                      have he5d_f : evalE5d dInOpt dlowerBaseS = false := by
                        unfold evalE5d
                        cases hdOpt : dInOpt with
                        | none => rfl
                        | some dInS =>
                          rw [hdOpt] at hd_in_unw
                          exact Bool.eq_false_iff.mpr fun hlt =>
                            not_lt.mpr (hdlower_base_le.trans hd_in_unw)
                              ((SInt.blt_iff_toReal_lt _ _).mp hlt)
                      refine step_letFun_matchEvalBox (step_letFun_matchEvalBox
                        (step_if_false_matchEvalBox he5d_f ?_))
                      · clear he5d_f
                        set denR := DInterval.add RmaxI halfI
                        set denB := DInterval.sub oneI (DInterval.sq (ptFA bminS))
                        by_cases hdenRB : (denR.posGuard && denB.posGuard) = true
                        · simp only [hdenRB, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                          rw [Bool.and_eq_true] at hdenRB
                          -- Fourth and fifth moments:
                          set K4I := DInterval.divPos (DInterval.sq (DInterval.add RmaxI oneI)) denR
                          set num5 := DInterval.add
                            (DInterval.add (DInterval.pow RmaxI 3) (DInterval.mulNat 2 (DInterval.sq RmaxI)))
                            (DInterval.add (DInterval.mulNat 3 RmaxI) (DInterval.ofURat ⟨3, 2⟩))
                          set K5I := DInterval.divPos num5 denR
                          set DL0Lo := SInt.maxZero (DInterval.sub (DInterval.mul RposI (ptFA asl0S)) (ptFA bsu0S)).lo
                          set DL1Lo := SInt.maxZero (DInterval.sub (DInterval.mul RnegI (ptFA asl1S)) (ptFA bsu1S)).lo
                          set corr0S := (DInterval.divPos (DInterval.sq (ptFA DL0Lo)) (ptFA denm0I.hi)).lo
                          set corr1S := (DInterval.divPos (DInterval.sq (ptFA DL1Lo)) (ptFA denm1I.hi)).lo
                          set c4u0S := (DInterval.sub (DInterval.mul RposI (ptFA bsu0S)) (ptFA corr0S)).hi
                          set c4u1S := (DInterval.sub (DInterval.mul RnegI (ptFA bsu1S)) (ptFA corr1S)).hi
                          have hdenR_mem := DInterval.mem_add hRmax_mem mem_half_uratG
                          have hK4_mem := DInterval.mem_divPos hdenRB.1
                            (DInterval.mem_sq (DInterval.mem_add hRmax_mem mem_one_natG)) hdenR_mem
                          have hdm0_pos := sint_blt_zero hdm0_b
                          have hdm1_pos := sint_blt_zero hdm1_b
                          have hcorr0_le : corr0S.toReal ≤
                              (max 0 (rPosTrue * asl0S.toReal - bsu0S.toReal)) ^ 2 / denm0I.hi.toReal := by
                            have hdl : DL0Lo.toReal ≤ max 0 (rPosTrue * asl0S.toReal - bsu0S.toReal) := by
                              dsimp [DL0Lo]; rw [SInt.toReal_maxZero]
                              exact max_le_max le_rfl
                                (DInterval.mem_sub (DInterval.mem_mul hRpos_mem (ptFA_mem asl0S)) (ptFA_mem bsu0S)).1
                            have hsq := pow_le_pow_left₀
                              (by dsimp [DL0Lo]; rw [SInt.toReal_maxZero]; exact le_max_left 0 _) hdl 2
                            exact (DInterval.mem_divPos ((DInterval.posGuard_iff _).mpr hdm0_pos)
                              (DInterval.mem_sq (ptFA_mem DL0Lo)) (ptFA_mem denm0I.hi)).1.trans
                              (div_le_div_of_nonneg_right hsq hdm0_pos.le)
                          have hcorr1_le : corr1S.toReal ≤
                              (max 0 (rNegTrue * asl1S.toReal - bsu1S.toReal)) ^ 2 / denm1I.hi.toReal := by
                            have hdl : DL1Lo.toReal ≤ max 0 (rNegTrue * asl1S.toReal - bsu1S.toReal) := by
                              dsimp [DL1Lo]; rw [SInt.toReal_maxZero]
                              exact max_le_max le_rfl
                                (DInterval.mem_sub (DInterval.mem_mul hRneg_mem (ptFA_mem asl1S)) (ptFA_mem bsu1S)).1
                            have hsq := pow_le_pow_left₀
                              (by dsimp [DL1Lo]; rw [SInt.toReal_maxZero]; exact le_max_left 0 _) hdl 2
                            exact (DInterval.mem_divPos ((DInterval.posGuard_iff _).mpr hdm1_pos)
                              (DInterval.mem_sq (ptFA_mem DL1Lo)) (ptFA_mem denm1I.hi)).1.trans
                              (div_le_div_of_nonneg_right hsq hdm1_pos.le)
                          obtain ⟨hc4_pos_t, hc4_pos_u⟩ := hhk0.2.2.2.2.2.1 denm0I.hi.toReal corr0S.toReal
                            hdm0_pos
                            (DInterval.mem_sub (DInterval.mem_mul hRpos_mem (ptFA_mem muS)) (ptFA_mem asl0S)).2
                            hcorr0_le
                          obtain ⟨hc4_neg_t, hc4_neg_u⟩ := hhk1.2.2.2.2.2.1 denm1I.hi.toReal corr1S.toReal
                            hdm1_pos
                            (DInterval.mem_sub (DInterval.mem_mul hRneg_mem (ptFA_mem muS)) (ptFA_mem asl1S)).2
                            hcorr1_le
                          have hc4u0 : posFourthMoment P ≤ c4u0S.toReal :=
                            hc4_pos_u.trans
                              (DInterval.mem_sub (DInterval.mem_mul hRpos_mem (ptFA_mem bsu0S)) (ptFA_mem corr0S)).2
                          have hc4u1 : negFourthMoment P ≤ c4u1S.toReal :=
                            hc4_neg_u.trans
                              (DInterval.mem_sub (DInterval.mem_mul hRneg_mem (ptFA_mem bsu1S)) (ptFA_mem corr1S)).2
                          by_cases hc4_neg_emp : (SInt.blt c4u0S SInt.zero || SInt.blt c4u1S SInt.zero) = true
                          · simp only [hc4_neg_emp, ↓reduceIte]
                            rw [Bool.or_eq_true] at hc4_neg_emp
                            rcases hc4_neg_emp with hc | hc
                            · have hnn : 0 ≤ posFourthMoment P := integral_nonneg fun _ => by positivity
                              linarith only [hnn, hc4u0, sint_blt_neg hc]
                            · have hnn : 0 ≤ negFourthMoment P := integral_nonneg fun _ => by positivity
                              linarith only [hnn, hc4u1, sint_blt_neg hc]
                          · simp only [hc4_neg_emp, Bool.false_eq_true, ↓reduceIte]
                            set MradS := SInt.min (DInterval.mul RmaxI (ptFA ruS)).hi
                              (DInterval.add oneI (DInterval.mul K4I (DInterval.sub (ptFA ruS) oneI))).hi
                            set diffTermI := DInterval.mul (DInterval.sub RposI RnegI) ⟨glS, guS⟩
                            set McHankS := (DInterval.sub
                              (DInterval.divNat
                                (DInterval.add (DInterval.mul (DInterval.add RposI RnegI) (ptFA ruS)) diffTermI) 2)
                              (DInterval.add (ptFA corr0S) (ptFA corr1S))).hi
                            set McS := SInt.min MradS McHankS
                            have hMrad_le : compensatedRadialM4 (max rNegTrue rPosTrue) ruS.toReal ≤ MradS.toReal := by
                              unfold compensatedRadialM4; dsimp [MradS]; rw [SInt.toReal_min]
                              exact min_le_min (DInterval.mem_mul hRmax_mem (ptFA_mem ruS)).2
                                (DInterval.mem_add mem_one_natG (DInterval.mem_mul hK4_mem
                                  (DInterval.mem_sub (ptFA_mem ruS) mem_one_natG))).2
                            have hM4_Mc : fourthMoment P ≤ McS.toReal := by
                              dsimp [McS]; rw [SInt.toReal_min]
                              refine le_min ((hP.fourthMoment_le_compensatedRadialM4 hsupp_sym hρ.2).trans hMrad_le) ?_
                              have hsum4 := (posFourthMoment_add_negFourthMoment h4).symm
                              have hbp_eq : posThirdMoment P = (thirdAbsoluteMoment P + thirdSignedMoment P) / 2 := by
                                linarith only [posThirdMoment_add_negThirdMoment hP, posThirdMoment_sub_negThirdMoment hP]
                              have hbn_eq : negThirdMoment P = (thirdAbsoluteMoment P - thirdSignedMoment P) / 2 := by
                                linarith only [posThirdMoment_add_negThirdMoment hP, posThirdMoment_sub_negThirdMoment hP]
                              have hlin_sum : rPosTrue * posThirdMoment P + rNegTrue * negThirdMoment P ≤
                                  ((rPosTrue + rNegTrue) * ruS.toReal + (rPosTrue - rNegTrue) * thirdSignedMoment P) / 2 := by
                                rw [hbp_eq, hbn_eq]
                                have hid : rPosTrue * ((thirdAbsoluteMoment P + thirdSignedMoment P) / 2) +
                                    rNegTrue * ((thirdAbsoluteMoment P - thirdSignedMoment P) / 2) =
                                    ((rPosTrue + rNegTrue) * thirdAbsoluteMoment P +
                                     (rPosTrue - rNegTrue) * thirdSignedMoment P) / 2 := by ring
                                have h1 := mul_le_mul_of_nonneg_left hρ.2
                                  (by linarith only [hrPos_pos, hrNeg_pos] : 0 ≤ rPosTrue + rNegTrue)
                                linarith only [hid, h1]
                              have hdi := (DInterval.mem_sub
                                (DInterval.mem_divNat
                                  (DInterval.mem_add
                                    (DInterval.mem_mul (DInterval.mem_add hRpos_mem hRneg_mem) (ptFA_mem ruS))
                                    (DInterval.mem_mul (DInterval.mem_sub hRpos_mem hRneg_mem)
                                      (show (⟨glS, guS⟩ : DInterval).mem (thirdSignedMoment P) from hγ)))
                                  (by decide : 1 ≤ 2))
                                (DInterval.mem_add (ptFA_mem corr0S) (ptFA_mem corr1S))).2
                              push_cast at hdi
                              linarith only [hsum4, hc4_pos_t, hc4_neg_t, hlin_sum, hdi]
                            obtain ⟨hdist0, hdist_le⟩ := gen_box_dist_le hrl_pos.le hρ hβ hγ
                            set rbLoS := SInt.min (DInterval.mul (ptFA rlS) (ptFA blS)).lo
                              (DInterval.mul (ptFA ruS) (ptFA blS)).lo
                            set rbHiS := SInt.max (DInterval.mul (ptFA rlS) (ptFA buS)).hi
                              (DInterval.mul (ptFA ruS) (ptFA buS)).hi
                            set distS := SInt.maxZero (SInt.max
                              (DInterval.sub (ptFA glS) (ptFA rbHiS)).lo
                              (DInterval.sub (ptFA rbLoS) (ptFA guS)).lo)
                            set gramLoS := (DInterval.add (DInterval.sq (ptFA rlS))
                              (DInterval.divPos (DInterval.sq (ptFA distS)) denB)).lo
                            by_cases hMc_emp : (SInt.blt McS oneI.lo || SInt.blt McS gramLoS) = true
                            · simp only [hMc_emp, ↓reduceIte]
                              rw [Bool.or_eq_true] at hMc_emp
                              rcases hMc_emp with hc | hc
                              · linarith only [(SInt.blt_iff_toReal_lt _ _).mp hc, mem_one_natG.1,
                                  hP.one_le_fourthMoment h4, hM4_Mc]
                              · have hlt := (SInt.blt_iff_toReal_lt _ _).mp hc
                                have hgram := hP.fourthMoment_ge_gram_projection h4
                                have hdenb_mem := DInterval.mem_sub mem_one_natG (DInterval.mem_sq (ptFA_mem bminS))
                                have hgram_lo := (DInterval.mem_add (DInterval.mem_sq (ptFA_mem rlS))
                                  (DInterval.mem_divPos hdenRB.2 (DInterval.mem_sq (ptFA_mem distS)) hdenb_mem)).1
                                have h1mb_pos : 0 < 1 - signedSecondMoment P ^ 2 := by
                                  have habs := hP.abs_signedSecondMoment_lt_one
                                  nlinarith only [habs, sq_abs (signedSecondMoment P), abs_nonneg (signedSecondMoment P)]
                                have hdsq : distS.toReal ^ 2 ≤
                                    (thirdSignedMoment P - thirdAbsoluteMoment P * signedSecondMoment P) ^ 2 := by
                                  have h1 := pow_le_pow_left₀ hdist0 hdist_le 2; rwa [sq_abs] at h1
                                have hquot_le := (div_le_div_of_nonneg_left (sq_nonneg _) h1mb_pos
                                  (by linarith only [hbmin_sq] : 1 - signedSecondMoment P ^ 2 ≤ 1 - bminS.toReal ^ 2)).trans
                                  (div_le_div_of_nonneg_right hdsq h1mb_pos.le)
                                have hρ2_le := pow_le_pow_left₀ hrl_pos.le hρ.1 2
                                linarith only [hlt, hM4_Mc, hgram, hgram_lo, hquot_le, hρ2_le]
                            · simp only [hMc_emp, Bool.false_eq_true, ↓reduceIte]
                              -- Fifth moment `etacS`:
                              set corr5_0S := (DInterval.divPos
                                (DInterval.sq (ptFA (SInt.maxZero (DInterval.sub (DInterval.mul RposI (ptFA bsl0S)) (ptFA c4u0S)).lo)))
                                (ptFA DU0I.hi)).lo
                              set corr5_1S := (DInterval.divPos
                                (DInterval.sq (ptFA (SInt.maxZero (DInterval.sub (DInterval.mul RnegI (ptFA bsl1S)) (ptFA c4u1S)).lo)))
                                (ptFA DU1I.hi)).lo
                              set etaRadS := SInt.min (DInterval.mul RmaxI (ptFA MradS)).hi
                                (DInterval.add oneI (DInterval.mul K5I (DInterval.sub (ptFA ruS) oneI))).hi
                              set etaHankS := (DInterval.sub
                                (DInterval.add (DInterval.mul RposI (ptFA c4u0S)) (DInterval.mul RnegI (ptFA c4u1S)))
                                (DInterval.add (ptFA corr5_0S) (ptFA corr5_1S))).hi
                              set etacS := SInt.min etaRadS (SInt.min (DInterval.mul RmaxI (ptFA McS)).hi etaHankS)
                              have hM5_etac : fifthAbsoluteMoment P ≤ etacS.toReal := by
                                set rMaxTrue := max rNegTrue rPosTrue
                                have hrMax_nn : 0 ≤ rMaxTrue := hrPos_pos.le.trans (le_max_right _ _)
                                have hK5_mem : K5I.mem
                                    ((rMaxTrue ^ 3 + 2 * rMaxTrue ^ 2 + 3 * rMaxTrue + 3 / 2) / (rMaxTrue + 1 / 2)) := by
                                  have hnum5 := DInterval.mem_add
                                    (DInterval.mem_add (DInterval.mem_pow hRmax_mem 3)
                                      (DInterval.mem_mulNat 2 (DInterval.mem_sq hRmax_mem)))
                                    (DInterval.mem_add (DInterval.mem_mulNat 3 hRmax_mem) mem_3_2_uratG)
                                  push_cast at hnum5
                                  simpa [K5I, num5, denR, add_assoc] using
                                    DInterval.mem_divPos hdenRB.1 hnum5 hdenR_mem
                                have hM5_rad : fifthAbsoluteMoment P ≤ etaRadS.toReal := by
                                  have hm5 := hP.fifthAbsoluteMoment_le_compensatedRadialM5 hsupp_sym hρ.2
                                  unfold compensatedRadialM5 at hm5
                                  dsimp [etaRadS, oneI]; rw [SInt.toReal_min]
                                  exact hm5.trans (min_le_min
                                    ((mul_le_mul_of_nonneg_left hMrad_le hrMax_nn).trans
                                      (DInterval.mem_mul hRmax_mem (ptFA_mem MradS)).2)
                                    (DInterval.mem_add mem_one_natG
                                      (DInterval.mem_mul hK5_mem (DInterval.mem_sub (ptFA_mem ruS) mem_one_natG))).2)
                                have hM5_RMc : fifthAbsoluteMoment P ≤ (DInterval.mul RmaxI (ptFA McS)).hi.toReal := by
                                  have hm5_le_rm4 : fifthAbsoluteMoment P ≤ rMaxTrue * fourthMoment P := by
                                    unfold fifthAbsoluteMoment fourthMoment
                                    rw [← integral_const_mul]
                                    refine integral_mono_ae h5 (h4.const_mul rMaxTrue) ?_
                                    filter_upwards [hsupp_sym] with x hx
                                    have hpow : |x| ^ 5 = |x| * x ^ 4 := by
                                      have h4abs : |x| ^ 4 = x ^ 4 := by
                                        rw [← abs_pow]; exact abs_of_nonneg (by positivity)
                                      rw [pow_succ', h4abs]
                                    rw [hpow]; exact mul_le_mul_of_nonneg_right hx (by positivity)
                                  exact (hm5_le_rm4.trans (mul_le_mul_of_nonneg_left hM4_Mc hrMax_nn)).trans
                                    (DInterval.mem_mul hRmax_mem (ptFA_mem McS)).2
                                have hM5_hk : fifthAbsoluteMoment P ≤ etaHankS.toReal := by
                                  have hDU0_pos := sint_blt_zero hDU0_b
                                  have hDU1_pos := sint_blt_zero hDU1_b
                                  have hcorr5_0 : corr5_0S.toReal ≤
                                      (max 0 (rPosTrue * bsl0S.toReal - c4u0S.toReal)) ^ 2 / DU0I.hi.toReal := by
                                    set d5_0 := SInt.maxZero (DInterval.sub (DInterval.mul RposI (ptFA bsl0S)) (ptFA c4u0S)).lo
                                    have hdl : d5_0.toReal ≤ max 0 (rPosTrue * bsl0S.toReal - c4u0S.toReal) := by
                                      dsimp [d5_0]; rw [SInt.toReal_maxZero]
                                      exact max_le_max le_rfl
                                        (DInterval.mem_sub (DInterval.mem_mul hRpos_mem (ptFA_mem bsl0S)) (ptFA_mem c4u0S)).1
                                    have hsq := pow_le_pow_left₀
                                      (by dsimp [d5_0]; rw [SInt.toReal_maxZero]; exact le_max_left 0 _) hdl 2
                                    exact (DInterval.mem_divPos ((DInterval.posGuard_iff _).mpr hDU0_pos)
                                      (DInterval.mem_sq (ptFA_mem d5_0)) (ptFA_mem DU0I.hi)).1.trans
                                      (div_le_div_of_nonneg_right hsq hDU0_pos.le)
                                  have hcorr5_1 : corr5_1S.toReal ≤
                                      (max 0 (rNegTrue * bsl1S.toReal - c4u1S.toReal)) ^ 2 / DU1I.hi.toReal := by
                                    set d5_1 := SInt.maxZero (DInterval.sub (DInterval.mul RnegI (ptFA bsl1S)) (ptFA c4u1S)).lo
                                    have hdl : d5_1.toReal ≤ max 0 (rNegTrue * bsl1S.toReal - c4u1S.toReal) := by
                                      dsimp [d5_1]; rw [SInt.toReal_maxZero]
                                      exact max_le_max le_rfl
                                        (DInterval.mem_sub (DInterval.mem_mul hRneg_mem (ptFA_mem bsl1S)) (ptFA_mem c4u1S)).1
                                    have hsq := pow_le_pow_left₀
                                      (by dsimp [d5_1]; rw [SInt.toReal_maxZero]; exact le_max_left 0 _) hdl 2
                                    exact (DInterval.mem_divPos ((DInterval.posGuard_iff _).mpr hDU1_pos)
                                      (DInterval.mem_sq (ptFA_mem d5_1)) (ptFA_mem DU1I.hi)).1.trans
                                      (div_le_div_of_nonneg_right hsq hDU1_pos.le)
                                  have hc5_0 := hhk0.2.2.2.2.2.2 DU0I.hi.toReal c4u0S.toReal corr5_0S.toReal
                                    hDU0_pos
                                    (DInterval.mem_sub (DInterval.mem_mul hRpos_mem (ptFA_mem asu0S)) (ptFA_mem bsl0S)).2
                                    hc4u0 hcorr5_0
                                  have hc5_1 := hhk1.2.2.2.2.2.2 DU1I.hi.toReal c4u1S.toReal corr5_1S.toReal
                                    hDU1_pos
                                    (DInterval.mem_sub (DInterval.mem_mul hRneg_mem (ptFA_mem asu1S)) (ptFA_mem bsl1S)).2
                                    hc4u1 hcorr5_1
                                  have hsum5 := (posFifthMoment_add_negFifthMoment h5).symm
                                  have hdi := (DInterval.mem_sub
                                    (DInterval.mem_add (DInterval.mem_mul hRpos_mem (ptFA_mem c4u0S))
                                      (DInterval.mem_mul hRneg_mem (ptFA_mem c4u1S)))
                                    (DInterval.mem_add (ptFA_mem corr5_0S) (ptFA_mem corr5_1S))).2
                                  linarith only [hsum5, hc5_0, hc5_1, hdi]
                                dsimp only [etacS]
                                rw [SInt.toReal_min etaRadS _,
                                  SInt.toReal_min (DInterval.mul RmaxI (ptFA McS)).hi etaHankS]
                                exact le_min hM5_rad (le_min hM5_RMc hM5_hk)
                              by_cases heta_emp : SInt.blt etacS oneI.lo = true
                              · simp only [heta_emp, ↓reduceIte]
                                linarith only [(SInt.blt_iff_toReal_lt _ _).mp heta_emp, mem_one_natG.1,
                                  hP.one_le_fifthAbsoluteMoment h5, hM5_etac]
                              · simp only [heta_emp, Bool.false_eq_true, ↓reduceIte]
                                -- `computeGenGapEndpointsDI`:
                                revert hd_in hd_in_unw
                                set gapEpRes : Option GenGapEpResult :=
                                  match dInOpt with
                                  | none => none
                                  | some dInS =>
                                    computeGenGapEndpointsDI plS puS mlS muS asl0S asu0S asl1S asu1S
                                      bsl0S bsl1S rlS guS RposI RnegI dInS
                                intro hd_in hd_in_unw
                                have hgapEp_sound : GapEpResSound P gapEpRes := by
                                  have hge_eq : gapEpRes = evalGapEpRes plS puS mlS muS asl0S asu0S asl1S asu1S
                                      bsl0S bsl1S rlS guS RposI RnegI dInOpt := rfl
                                  rw [hge_eq]; unfold evalGapEpRes
                                  cases hdOpt : dInOpt with
                                  | none => trivial
                                  | some dInS =>
                                    rw [hdOpt] at hd_in_unw
                                    dsimp only
                                    cases hcomp : computeGenGapEndpointsDI plS puS mlS muS asl0S asu0S
                                        asl1S asu1S bsl0S bsl1S rlS guS RposI RnegI dInS with
                                    | none => trivial
                                    | some res =>
                                      have hcs := computeGenGapEndpointsDI_sound hP hRneg_mem hRpos_mem hsupp
                                        hpl_pos hpu_lt1 hpb hm ha0 ha1 hb0.1 hb1.1
                                        hrl_pos.le hρ hγ.2 hd_in_unw hcomp
                                      cases res with
                                      | empty => exact hcs
                                      | ok ep => exact hcs
                                have hgapRes_ne : gapEpRes ≠ some GenGapEpResult.empty := by
                                  intro hemp; rw [hemp] at hgapEp_sound; exact hgapEp_sound
                                refine step_noEmpty_matchEvalBox hgapRes_ne ?_
                                · revert hgapEp_sound hgapRes_ne
                                  set gapEpOpt : Option GenGapEndpoints :=
                                    match gapEpRes with
                                    | some (.ok ep) => some ep
                                    | _ => none
                                  intro hgapEp_sound hgapRes_ne
                                  have hgapOpt_sound : GapEpOptSound P gapEpOpt := by
                                    have hgo_eq : gapEpOpt = evalGapEpOpt gapEpRes := rfl
                                    rw [hgo_eq]; unfold evalGapEpOpt
                                    rcases hgapRes : gapEpRes with _ | (_ | ep)
                                    · trivial
                                    · exact False.elim (hgapRes_ne hgapRes)
                                    · rw [hgapRes] at hgapEp_sound; exact hgapEp_sound
                                  set ko := precomputeGenBox4KOmegaUnlic RnegI rlS ruS blS buS glS guS muS
                                    asu0S asu1S bsl0S bsl1S c4u0S c4u1S McS
                                  obtain ⟨hk1_mem, hu_mem, hko_d0, hko_d, hko_lv, _hko_gp, hko_bj,
                                    hko_ch, hko_dl0, hko_dl⟩ :=
                                    precomputeGenBox4KOmegaUnlic_sound hP hRneg_mem hsupp h4 hrl_pos
                                      (sint_blt_zero hasu0_b) (sint_blt_zero hasu1_b)
                                      hρ hβ hγ hm.2 ⟨mlS.toReal, hm.1⟩ ha0 ha1 hb0 hb1 hc4u0 hc4u1 hM4_Mc
                                  by_cases hko_emp : (SInt.blt ko.kHiS ko.kLoS || SInt.blt ko.uhiS ko.uloS) = true
                                  · simp -zetaDelta only [hko_emp, ↓reduceIte]
                                    rw [Bool.or_eq_true] at hko_emp
                                    rcases hko_emp with hc | hc
                                    · linarith only [hk1_mem.1, hk1_mem.2, (SInt.blt_iff_toReal_lt _ _).mp hc]
                                    · linarith only [hu_mem.1, hu_mem.2, (SInt.blt_iff_toReal_lt _ _).mp hc]
                                  · simp -zetaDelta only [hko_emp, Bool.false_eq_true, ↓reduceIte]
                                    cases hsqMc : DInterval.sqrtChecked (DInterval.sub (ptFA McS) oneI) with
                                    | none => trivial
                                    | some sqMcM1 =>
                                    cases hsqN : DInterval.sqrtCheckedPos (DInterval.ofNat N) with
                                    | none => trivial
                                    | some sqrtNI =>
                                      dsimp -zetaDelta only
                                      set gAbsHiS := SInt.min ruS
                                        (SInt.min (SInt.max (SInt.absVal glS) (SInt.absVal guS)) sqMcM1.hi)
                                      have hsqMc_mem := DInterval.mem_sqrtChecked hsqMc
                                        (DInterval.mem_sub (ptFA_mem McS) mem_one_natG)
                                      have hgAbs_ge : |thirdSignedMoment P| ≤ gAbsHiS.toReal := by
                                        dsimp [gAbsHiS]; rw [SInt.toReal_min, SInt.toReal_min]
                                        refine le_min ((abs_thirdSignedMoment_le_thirdAbsoluteMoment P).trans hρ.2)
                                          (le_min ?_ ((hP.abs_thirdSignedMoment_le_sqrt_sub_one h4 hM4_Mc).2.trans hsqMc_mem.2))
                                        rw [SInt.toReal_max, SInt.toReal_absVal, SInt.toReal_absVal]
                                        refine abs_le.mpr ⟨?_, ?_⟩
                                        · linarith [neg_le_abs glS.toReal, hγ.1, le_max_left |glS.toReal| |guS.toReal|]
                                        · linarith [le_abs_self guS.toReal, hγ.2, le_max_right |glS.toReal| |guS.toReal|]
                                      cases h6 : sixthDI N RmaxI (ptFA McS) (ptFA gAbsHiS) (ptFA etacS) with
                                      | none => trivial
                                      | some lTriple =>
                                        rcases lTriple with ⟨l0Hi, lhHi, l2Hi⟩
                                        dsimp -zetaDelta only
                                        set denUniv := DInterval.add (DInterval.mulNat 2 (ptFA McS)) (DInterval.ofNat 6)
                                        by_cases hdenU : denUniv.posGuard = true
                                        · simp -zetaDelta only [hdenU, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                                          set aUnivI := DInterval.divPos (DInterval.ofURat ⟨1681, 625⟩) denUniv
                                          by_cases haU : aUnivI.posGuard = true
                                          · simp -zetaDelta only [haU, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                                            set mUnivI := DInterval.divPos (DInterval.ofNat 2) aUnivI
                                            cases hhcU : highBestDI false N (ptFA McS) (ptFA aUnivI.lo)
                                                (DInterval.ofURat ⟨3, 5⟩) (ptFA mUnivI.hi) windowPoolURats with
                                            | none => trivial
                                            | some hcUniv =>
                                              dsimp -zetaDelta only
                                              -- Universal + optional central-gap Fourier bound `(kfHi, slopeHi)`:
                                              obtain ⟨hN2, hg37, hl0_nn, hlh_nn, hl2_nn,
                                                A_v, Z_v, M6_v, c0_v, c1_v, a0_v, b0_v,
                                                hA_v, hZ_v, hM6_v, hc0_v, hc1_v, ha0_pos, ha0_v,
                                                hb0_pos, hb0_v, hl0_v, hlh_v, hl2_v⟩ :=
                                                sixthDI_sound hP hsupp_sym hM4_Mc hgAbs_ge hM5_etac
                                                  hRmax_mem (ptFA_mem McS) (ptFA_mem gAbsHiS) (ptFA_mem etacS) h6
                                              set vPl := (DInterval.mul (ptFA plS) (DInterval.sub oneI (ptFA plS))).lo
                                              set vPu := (DInterval.mul (ptFA puS) (DInterval.sub oneI (ptFA puS))).lo
                                              set evLo := (DInterval.mulNat 2 (ptFA (SInt.min vPl vPu))).lo
                                              have hevLo_le : evLo.toReal ≤
                                                  2 * (P : Measure ℝ).real (Ioi 0) * (1 - (P : Measure ℝ).real (Ioi 0)) := by
                                                set pAct := (P : Measure ℝ).real (Ioi 0)
                                                have hvPl : vPl.toReal ≤ plS.toReal * (1 - plS.toReal) :=
                                                  (DInterval.mem_mul (ptFA_mem plS)
                                                    (DInterval.mem_sub mem_one_natG (ptFA_mem plS))).1
                                                have hvPu : vPu.toReal ≤ puS.toReal * (1 - puS.toReal) :=
                                                  (DInterval.mem_mul (ptFA_mem puS)
                                                    (DInterval.mem_sub mem_one_natG (ptFA_mem puS))).1
                                                have hconc : min (plS.toReal * (1 - plS.toReal))
                                                    (puS.toReal * (1 - puS.toReal)) ≤ pAct * (1 - pAct) := by
                                                  by_cases hsum1 : plS.toReal + puS.toReal ≤ 1
                                                  · refine (min_le_left _ _).trans ?_
                                                    have hid_p : pAct * (1 - pAct) - plS.toReal * (1 - plS.toReal) =
                                                        (pAct - plS.toReal) * (1 - pAct - plS.toReal) := by ring
                                                    have hnn_p := mul_nonneg (sub_nonneg.mpr hpb.1)
                                                      (by linarith only [hpb.2, hsum1] : 0 ≤ 1 - pAct - plS.toReal)
                                                    linarith only [hid_p, hnn_p]
                                                  · refine (min_le_right _ _).trans ?_
                                                    have hid_p : pAct * (1 - pAct) - puS.toReal * (1 - puS.toReal) =
                                                        (puS.toReal - pAct) * (pAct + puS.toReal - 1) := by ring
                                                    have hgt : 1 < plS.toReal + puS.toReal := not_le.mp hsum1
                                                    have hnn_p := mul_nonneg (sub_nonneg.mpr hpb.2)
                                                      (by linarith only [hpb.1, hgt] : 0 ≤ pAct + puS.toReal - 1)
                                                    linarith only [hid_p, hnn_p]
                                                have hm2 := (DInterval.mem_mulNat 2
                                                  (ptFA_mem (SInt.min vPl vPu))).1
                                                push_cast at hm2
                                                rw [SInt.toReal_min] at hm2
                                                have hmin := (min_le_min hvPl hvPu).trans hconc
                                                linarith only [hm2, hmin]
                                              -- Bound `√n * fourierHighIntegral P n ≤ hcHi.toReal`:
                                              revert hgapOpt_sound
                                              set hcHi : SInt := capSIntOpt
                                                (match gapEpOpt with
                                                 | some ep =>
                                                   let dGapLo := SInt.add ep.Al0S ep.Bl0S
                                                   if SInt.blt SInt.zero ep.Al0S && SInt.blt SInt.zero ep.Bl0S &&
                                                      SInt.blt SInt.zero evLo && SInt.blt SInt.zero dGapLo then
                                                     let mevHi := (DInterval.divPos (DInterval.ofNat 2) (ptFA evLo)).hi
                                                     match highBestDI false N (ptFA McS) (ptFA evLo) (ptFA dGapLo)
                                                         (ptFA mevHi) windowPoolURats with
                                                     | some hcGap => SInt.min hcUniv hcGap
                                                     | none => hcUniv
                                                   else hcUniv
                                                 | none => hcUniv)
                                                hcCapSOpt
                                              intro hgapOpt_sound
                                              have hhcU_bound : Real.sqrt (n : ℝ) * fourierHighIntegral P n ≤
                                                  hcUniv.toReal ∧ 0 ≤ hcUniv.toReal := by
                                                have h1681 : (DInterval.ofURat ⟨1681, 625⟩).mem ((2 - (3 / 5 : ℝ) ^ 2) ^ 2) := by
                                                  have hm0 := DInterval.mem_ofURat (q := ⟨1681, 625⟩) (by decide)
                                                  simpa [URat.toReal, show (1681 : ℝ) / 625 = (2 - (3 / 5 : ℝ) ^ 2) ^ 2 by norm_num]
                                                    using hm0
                                                have hdenU_mem : denUniv.mem (2 * McS.toReal + 6) := by
                                                  simpa [denUniv] using DInterval.mem_add
                                                    (DInterval.mem_mulNat 2 (ptFA_mem McS)) (DInterval.mem_ofNat 6)
                                                have haU_mem : aUnivI.mem (separatedPairMassLower McS.toReal (3 / 5)) :=
                                                  DInterval.mem_divPos hdenU h1681 hdenU_mem
                                                have hmU_mem : mUnivI.mem (2 / separatedPairMassLower McS.toReal (3 / 5)) :=
                                                  DInterval.mem_divPos haU mem_two_natG haU_mem
                                                have h35_mem : (DInterval.ofURat ⟨3, 5⟩).mem (3 / 5 : ℝ) := by
                                                  simpa [URat.toReal] using DInterval.mem_ofURat (q := ⟨3, 5⟩) (by decide)
                                                obtain ⟨w, _, vU, _, hvU_le, _, _, ha_p, _, _, hr0, hr14,
                                                  hg1_u, hg3_u, hg5_u, hg6_u, hg1_opt_u, href_u⟩ :=
                                                  highBestDI_sound (ptFA_mem McS) (ptFA_mem aUnivI.lo) h35_mem
                                                    (ptFA_mem mUnivI.hi) hhcU
                                                have hd2 : (3 / 5 : ℝ) ^ 2 < 2 := by norm_num
                                                have hmass_u := haU_mem.1.trans (hP.separatedPairEvent_mass_lower h4 hM4_Mc hd2)
                                                have hmE_u := (hP.pairCondSqDist_separatedPairEvent_le h4 hM4_Mc hd2).trans hmU_mem.2
                                                rcases href_u with ⟨hg4_u, hv0, hv_ref⟩ | ⟨_, hv0, hv_bas⟩
                                                · exact ⟨(hP.sqrt_mul_fourierHighIntegral_le_refined_floor h4 hM4_Mc
                                                    (measurableSet_separatedPairEvent (3 / 5)) ha_p hmass_u
                                                    (by norm_num) (ae_separation_separatedPairEvent P (3 / 5))
                                                    hr0 hr14 hmE_u hNn_real hg1_u hg3_u hg5_u hg6_u
                                                    hg1_opt_u hg4_u).trans (hv_ref.trans hvU_le), hv0.trans hvU_le⟩
                                                · exact ⟨(hP.sqrt_mul_fourierHighIntegral_le_basic_floor h4 hM4_Mc
                                                    (measurableSet_separatedPairEvent (3 / 5)) ha_p hmass_u
                                                    (by norm_num) (ae_separation_separatedPairEvent P (3 / 5))
                                                    hr0 hr14 hmE_u hNn_real hg1_u hg3_u hg5_u hg6_u).trans
                                                    (hv_bas.trans hvU_le), hv0.trans hvU_le⟩
                                              have hhc_bound : Real.sqrt (n : ℝ) * fourierHighIntegral P n ≤
                                                  hcHi.toReal ∧ 0 ≤ hcHi.toReal := by
                                                refine capSIntOpt_high_sound ?_ hhc_cap
                                                cases hgo : gapEpOpt with
                                                | none => exact hhcU_bound.1
                                                | some ep =>
                                                  rw [hgo] at hgapOpt_sound
                                                  obtain ⟨gc, hgcL, hgcR, _, hAl_le, _, _, hBl_le, _⟩ := hgapOpt_sound
                                                  dsimp only
                                                  split_ifs with hgc_cond
                                                  · simp only [Bool.and_eq_true] at hgc_cond
                                                    rcases hgc_cond with ⟨⟨⟨hAl_pos_b, hBl_pos_b⟩, hev_pos_b⟩, hdG_pos_b⟩
                                                    set mevHi := (DInterval.divPos (DInterval.ofNat 2) (ptFA evLo)).hi
                                                    cases hhcG : highBestDI false N (ptFA McS) (ptFA evLo)
                                                        (ptFA (SInt.add ep.Al0S ep.Bl0S)) (ptFA mevHi) windowPoolURats with
                                                    | none => exact hhcU_bound.1
                                                    | some hcGap =>
                                                      rw [SInt.toReal_min]
                                                      have hev_pos := sint_blt_zero hev_pos_b
                                                      have hgap_ae : ∀ᵐ x ∂(P : Measure ℝ), x ≤ -(-gc.left) ∨ gc.right ≤ x :=
                                                        measure_Ioo_eq_zero_iff_ae_le_or_ge.mp
                                                          (by simpa only [neg_neg] using gc.measure_gap)
                                                      have h0_atom := no_zero_atom_of_central_gap
                                                        (neg_pos.mpr hgcL) hgcR hgap_ae
                                                      obtain ⟨hmass_o, _, hcond_o⟩ :=
                                                        hP.pairCondSqDist_strict_oppSign_of_no_zero_atom h0_atom
                                                      have hd_ae_o : ∀ᵐ p ∂(pairLaw P).restrict {p : ℝ × ℝ | p.1 * p.2 < 0},
                                                          (SInt.add ep.Al0S ep.Bl0S).toReal ≤ |p.1 - p.2| := by
                                                        refine (ae_dist_ge_of_central_gap_strict_oppSign
                                                          (neg_pos.mpr hgcL).le hgcR.le hgap_ae).mono fun _ hp => ?_
                                                        rw [SInt.toReal_add]; linarith only [hAl_le, hBl_le, hp]
                                                      have hmev_mem := DInterval.mem_divPos
                                                        ((DInterval.posGuard_iff (ptFA evLo)).mpr hev_pos) mem_two_natG (ptFA_mem evLo)
                                                      have hmE_o : pairCondSqDist P {p : ℝ × ℝ | p.1 * p.2 < 0} ≤ mevHi.toReal := by
                                                        rw [hcond_o]
                                                        exact (hP.oppSign_pairCondSqDist_le_two_div hev_pos hevLo_le).trans hmev_mem.2
                                                      obtain ⟨w, _, vG, _, hvG_le, _, _, _, hd_p, _, hr0, hr14,
                                                        hg1_g, hg3_g, hg5_g, hg6_g, hg1_opt_g, href_g⟩ :=
                                                        highBestDI_sound (ptFA_mem McS) (ptFA_mem evLo)
                                                          (ptFA_mem (SInt.add ep.Al0S ep.Bl0S)) (ptFA_mem mevHi) hhcG
                                                      rcases href_g with ⟨hg4_g, _, hv_ref⟩ | ⟨_, _, hv_bas⟩
                                                      · exact le_min hhcU_bound.1
                                                          ((hP.sqrt_mul_fourierHighIntegral_le_refined_floor h4 hM4_Mc
                                                            measurableSet_strict_oppSign hev_pos (hevLo_le.trans_eq hmass_o.symm)
                                                            hd_p hd_ae_o hr0 hr14 hmE_o hNn_real hg1_g hg3_g hg5_g hg6_g
                                                            hg1_opt_g hg4_g).trans (hv_ref.trans hvG_le))
                                                      · exact le_min hhcU_bound.1
                                                          ((hP.sqrt_mul_fourierHighIntegral_le_basic_floor h4 hM4_Mc
                                                            measurableSet_strict_oppSign hev_pos (hevLo_le.trans_eq hmass_o.symm)
                                                            hd_p hd_ae_o hr0 hr14 hmE_o hNn_real hg1_g hg3_g hg5_g hg6_g).trans
                                                            (hv_bas.trans hvG_le))
                                                  · exact hhcU_bound.1
                                              -- Combine `(l0Hi, lhHi, l2Hi)` + `hcHi` into `(kfHi, slopeHi)`:
                                              obtain ⟨hsqN_mem, hsqN_pg, _⟩ :=
                                                DInterval.mem_sqrtCheckedPos hsqN (DInterval.mem_ofNat N)
                                              have hsqN_lo_pos := (DInterval.posGuard_iff sqrtNI).mp hsqN_pg
                                              set kfHi := (DInterval.mul (DInterval.ofURat ⟨16, 25⟩)
                                                (DInterval.add (ptFA (SInt.add l0Hi hcHi))
                                                  (DInterval.divPos (ptFA l2Hi) (ptFA sqrtNI.lo)))).hi
                                              set slopeHi := (DInterval.mul (DInterval.ofURat ⟨16, 25⟩) (ptFA lhHi)).hi
                                              have h1625_mem : (DInterval.ofURat ⟨16, 25⟩).mem (16 / 25 : ℝ) := by
                                                simpa [URat.toReal] using DInterval.mem_ofURat (q := ⟨16, 25⟩) (by decide)
                                              have hsl_nn : 0 ≤ slopeHi.toReal :=
                                                (mul_nonneg (by norm_num : (0 : ℝ) ≤ 16 / 25) hlh_nn).trans
                                                  (DInterval.mem_mul h1625_mem (ptFA_mem lhHi)).2
                                              have hf_base : |fourierRemainderE P n H| ≤
                                                  kfHi.toReal + slopeHi.toReal * |H| := by
                                                have h6_int := integrable_sixth_of_ae_abs_le hsupp_sym
                                                have hlow := hP.fourierLowIntegral_le_uniform_triangle h6_int
                                                  hN2 hNn_real H hA_v hZ_v hM4_Mc hM6_v hgAbs_ge hg37
                                                  hc0_v hc1_v ha0_pos ha0_v hb0_pos hb0_v
                                                have h2pi_le : 2 / Real.pi ≤ 16 / 25 :=
                                                  two_div_pi_lt_sixteen_div_twenty_five.le
                                                have hlin_cap := fourier_remainder_linear_cap
                                                  (hP.abs_fourierRemainderE_le_of_low_high hn_pos H hlow hhc_bound.1)
                                                  h2pi_le hNR_pos hNn_real
                                                  (triangleLowL0_nonneg_of_lowLambda (by linarith) hc0_v hc1_v
                                                    ((abs_nonneg _).trans hZ_v) ((abs_nonneg _).trans hA_v)
                                                    ((abs_nonneg _).trans hgAbs_ge))
                                                  (mul_nonneg (Real.sqrt_nonneg _) (fourierHighIntegral_nonneg P n) |>.trans hhc_bound.1)
                                                  (pairedLowL2_nonneg_of_M6 A_v Z_v ((sixthMoment_nonneg P).trans hM6_v)
                                                    gAbsHiS.toReal ha0_pos hb0_pos)
                                                  (triangleLowLH_nonneg_of_lowLambda (by linarith) hc0_v
                                                    ((abs_nonneg _).trans hA_v) gAbsHiS.toReal)
                                                have hkf_di := (DInterval.mem_mul h1625_mem
                                                  (DInterval.mem_add (ptFA_mem (SInt.add l0Hi hcHi))
                                                    (DInterval.mem_divPos ((DInterval.posGuard_iff (ptFA sqrtNI.lo)).mpr hsqN_lo_pos)
                                                      (ptFA_mem l2Hi) (ptFA_mem sqrtNI.lo)))).2
                                                rw [SInt.toReal_add] at hkf_di
                                                have hsl_di := (DInterval.mem_mul h1625_mem (ptFA_mem lhHi)).2
                                                have hl2_div : pairedLowL2 A_v Z_v M6_v gAbsHiS.toReal a0_v b0_v /
                                                    Real.sqrt (N : ℝ) ≤ l2Hi.toReal / sqrtNI.lo.toReal :=
                                                  (div_le_div_of_nonneg_left
                                                    (pairedLowL2_nonneg_of_M6 A_v Z_v ((sixthMoment_nonneg P).trans hM6_v)
                                                      gAbsHiS.toReal ha0_pos hb0_pos)
                                                    hsqN_lo_pos hsqN_mem.1).trans
                                                    (div_le_div_of_nonneg_right hl2_v hsqN_lo_pos.le)
                                                have hkf_step : (16 / 25 : ℝ) *
                                                    (triangleLowL0 c0_v c1_v Z_v A_v gAbsHiS.toReal + hcHi.toReal +
                                                      pairedLowL2 A_v Z_v M6_v gAbsHiS.toReal a0_v b0_v / Real.sqrt (N : ℝ)) ≤
                                                    kfHi.toReal :=
                                                  (mul_le_mul_of_nonneg_left
                                                    (by linarith only [hl0_v, hl2_div])
                                                    (by norm_num : (0 : ℝ) ≤ 16 / 25)).trans hkf_di
                                                have hsl_step := mul_le_mul_of_nonneg_right
                                                  ((mul_le_mul_of_nonneg_left hlh_v (by norm_num)).trans hsl_di)
                                                  (abs_nonneg H)
                                                linarith only [hlin_cap, hkf_step, hsl_step]
                                              -- Optional `pfOpt`:
                                              revert hgapOpt_sound
                                              set pfOpt : Option (SInt × SInt) :=
                                                match gapEpOpt with
                                                | some ep =>
                                                  let dPairLo := SInt.add ep.Al0S ep.Bl0S
                                                  if SInt.blt SInt.zero ep.Al0S && SInt.blt SInt.zero ep.Bl0S &&
                                                     SInt.blt SInt.zero evLo && SInt.blt SInt.zero dPairLo then
                                                    pairedFourierDIWithHCap N RmaxI McS etacS glS guS evLo dPairLo hcCapSOpt
                                                  else none
                                                | none => none
                                              intro hgapOpt_sound
                                              have hpf_sound : match pfOpt with
                                                  | none => True
                                                  | some (pfKf, pfSf) =>
                                                    0 ≤ pfSf.toReal ∧
                                                      |fourierRemainderE P n H| ≤ pfKf.toReal + pfSf.toReal * |H| := by
                                                dsimp only [pfOpt]
                                                cases hgo : gapEpOpt with
                                                | none => trivial
                                                | some ep =>
                                                  rw [hgo] at hgapOpt_sound
                                                  obtain ⟨gc, hgcL, hgcR, _, hAl_le, _, _, hBl_le, _⟩ := hgapOpt_sound
                                                  dsimp only
                                                  split_ifs with hpf_cond
                                                  · cases hpf_eq : pairedFourierDIWithHCap N RmaxI McS etacS glS guS evLo
                                                        (SInt.add ep.Al0S ep.Bl0S) hcCapSOpt with
                                                    | none => trivial
                                                    | some pfPair =>
                                                      rcases pfPair with ⟨pfKf, pfSf⟩
                                                      have hgap_ae : ∀ᵐ x ∂(P : Measure ℝ), x ≤ -(-gc.left) ∨ gc.right ≤ x :=
                                                        measure_Ioo_eq_zero_iff_ae_le_or_ge.mp
                                                          (by simpa only [neg_neg] using gc.measure_gap)
                                                      have hd_sum : (SInt.add ep.Al0S ep.Bl0S).toReal ≤ -gc.left + gc.right := by
                                                        rw [SInt.toReal_add]; linarith only [hAl_le, hBl_le]
                                                      have hs := pairedFourierDIWithHCap_sound hP hNn H hRmax_mem hsupp_sym
                                                        (neg_pos.mpr hgcL) hgcR hgap_ae hM4_Mc hM5_etac hγ
                                                        hevLo_le hd_sum hhc_cap hpf_eq
                                                      exact ⟨hs.2.1, hs.2.2⟩
                                                  · trivial
                                              -- Constant term `AS`, `dlowerS`, `Al0S`, `Bl0S`:
                                              set wpI := DInterval.sub (ptFA sigma10DI.lo) oneI
                                              set aUnlicFrom := fun (chS : SInt) =>
                                                (DInterval.sub
                                                  (DInterval.sub
                                                    (DInterval.add (DInterval.add (ptDI002 ko.bjS) (ptDI002 chS))
                                                      (DInterval.divNat (DInterval.pow (ptDI002 ruS) 3) 4))
                                                    (DInterval.divNat (ptDI002 rlS) 2))
                                                  ko.lossValI).hi
                                              have haUnlic_sound : ∀ chS : SInt,
                                                  3 * (thirdAbsoluteMoment P * supportGapJ1 P - supportGapJ2 P) ≤ chS.toReal →
                                                  3 * signedSecondMoment P * supportGapJ P / 2 +
                                                      3 * thirdAbsoluteMoment P * supportGapJ1 P - 3 * supportGapJ2 P - kqMoment P ≤
                                                    (aUnlicFrom chS).toReal := by
                                                intro chS hch
                                                have hcA := hP.constantTerm_le_Aconst h5 hrl_pos.le hρ hko_d0 hko_d hko_bj hch
                                                have hdi := (DInterval.mem_sub
                                                  (DInterval.mem_sub
                                                    (DInterval.mem_add
                                                      (DInterval.mem_add (ptDI_memG ko.bjS) (ptDI_memG chS))
                                                      (DInterval.mem_divNat (DInterval.mem_pow (ptDI_memG ruS) 3) (by decide : 1 ≤ 4)))
                                                    (DInterval.mem_divNat (ptDI_memG rlS) (by decide : 1 ≤ 2)))
                                                  hko_lv).2
                                                push_cast at hdi
                                                exact hcA.trans hdi
                                              revert hd_in hd_in_unw hgapOpt_sound
                                              set licQuad : SInt × SInt × SInt × SInt :=
                                                match gapEpOpt, dInOpt with
                                                | some ep, some dInS =>
                                                  let wmI := DInterval.add (ptDI002 sigma10DI.lo) oneI
                                                  if wpI.posGuard && wmI.posGuard &&
                                                     SInt.ble SInt.zero ep.Al0S && SInt.ble ep.Al0S ep.AuS &&
                                                     SInt.ble SInt.zero ep.Bl0S && SInt.ble ep.Bl0S ep.BuS then
                                                    let dlowerNew := SInt.max ko.dlowerBaseS ep.mqLoS
                                                    let gMaxHi := SInt.max (centralGapGAtRDI ep.AuS rlS).hi
                                                      (centralGapGAtRDI ep.AuS ruS).hi
                                                    let centralI := DInterval.mulNat 3 (DInterval.mul (ptDI002 muS) (ptDI002 gMaxHi))
                                                    let kpI := DInterval.sq (ptDI002 (SInt.maxZero (DInterval.sub (ptDI002 ruS) (ptDI002 ep.Bl0S)).hi))
                                                    let kmI := DInterval.sq (DInterval.sub RnegI (ptDI002 rlS))
                                                    let tpS := SInt.min
                                                      (SInt.maxZero (DInterval.sub (ptDI002 bsu0S)
                                                        (DInterval.mul (ptDI002 mlS) (DInterval.sq (ptDI002 ep.Bl0S)))).hi)
                                                      (DInterval.divPos (ptDI002 ep.doutS) wpI).hi
                                                    let tmS := SInt.min
                                                      (SInt.maxZero (DInterval.sub (ptDI002 bsu1S)
                                                        (DInterval.mul (ptDI002 mlS) (DInterval.sq (ptDI002 ep.Al0S)))).hi)
                                                      (DInterval.divPos (ptDI002 ep.doutS) wmI).hi
                                                    let coeffCS := (DInterval.divNat
                                                      (DInterval.mulNat 3 (ptDI002 (SInt.max (DInterval.divPos kpI wpI).hi
                                                        (DInterval.divPos kmI wmI).hi))) 8).hi
                                                    let outer1S := (DInterval.mul (ptDI002 coeffCS) (ptDI002 ep.doutS)).hi
                                                    let outer2S := (DInterval.divNat
                                                      (DInterval.mulNat 3
                                                        (DInterval.add (DInterval.mul kpI (ptDI002 tpS))
                                                          (DInterval.mul kmI (ptDI002 tmS)))) 8).hi
                                                    let chNew := SInt.min ko.chargeUnlicS
                                                      (DInterval.add centralI (ptDI002 (SInt.min outer1S outer2S))).hi
                                                    let wLoS := (DInterval.add
                                                      (DInterval.divNat
                                                        (DInterval.mul (DInterval.add (DInterval.ofNat 3) (ptDI002 sigma10DI.lo)) (ptDI002 rlS)) 2)
                                                      (ptDI002 glS)).lo
                                                    let wHiS := (DInterval.add
                                                      (DInterval.divNat
                                                        (DInterval.mul (DInterval.add (DInterval.ofNat 3) (ptDI002 sigma10DI.hi)) (ptDI002 ruS)) 2)
                                                      (ptDI002 guS)).hi
                                                    let leadHiS := (DInterval.mul ⟨blS, buS⟩ ⟨wLoS, wHiS⟩).hi
                                                    let AcentralS := (DInterval.sub
                                                      (DInterval.sub
                                                        (DInterval.add
                                                          (DInterval.sub (DInterval.add (ptDI002 leadHiS) centralI)
                                                            (DInterval.mul (ptDI002 coeffCS) (ptDI002 ep.mqLoS)))
                                                          (DInterval.divNat (DInterval.pow (ptDI002 ruS) 3) 4))
                                                        (DInterval.divNat (ptDI002 rlS) 2))
                                                      ko.lossValI).hi
                                                    let priceCentralS := (DInterval.sub (DInterval.divNat (ptDI002 blS) 2) (ptDI002 coeffCS)).lo
                                                    let dForPrice := if SInt.ble SInt.zero priceCentralS then dlowerNew else dInS
                                                    let AcEffS := (DInterval.sub (ptDI002 AcentralS)
                                                      (DInterval.mul (ptDI002 priceCentralS) (ptDI002 dForPrice))).hi
                                                    (dlowerNew, SInt.min (aUnlicFrom chNew) AcEffS, ep.Al0S, ep.Bl0S)
                                                  else
                                                    (ko.dlowerBaseS, aUnlicFrom ko.chargeUnlicS, SInt.zero, SInt.zero)
                                                | _, _ =>
                                                  (ko.dlowerBaseS, aUnlicFrom ko.chargeUnlicS, SInt.zero, SInt.zero)
                                              intro hd_in hd_in_unw hgapOpt_sound
                                              have hlic_sound :
                                                  let (dlowerS, AS, Al0S, Bl0S) := licQuad
                                                  0 ≤ dlowerS.toReal ∧ dlowerS.toReal ≤ supportGapDefect P ∧
                                                  3 * signedSecondMoment P * supportGapJ P / 2 +
                                                      3 * thirdAbsoluteMoment P * supportGapJ1 P - 3 * supportGapJ2 P - kqMoment P ≤
                                                    AS.toReal ∧
                                                  (0 < Al0S.toReal ∨ 0 < Bl0S.toReal →
                                                    ∃ g : BoundedSupportGap P, g.left < 0 ∧ 0 < g.right ∧
                                                      Al0S.toReal ≤ -g.left ∧ Bl0S.toReal ≤ g.right) := by
                                                dsimp -zeta -zetaDelta only [licQuad]
                                                cases hgo : gapEpOpt with
                                                | none =>
                                                  dsimp -zeta -zetaDelta only
                                                  refine ⟨hko_dl0, hko_dl, haUnlic_sound ko.chargeUnlicS hko_ch, ?_⟩
                                                  rw [SInt.toReal_zero]; intro h0; rcases h0 with h0 | h0 <;> exact False.elim (lt_irrefl 0 h0)
                                                | some ep =>
                                                  cases hdOpt : dInOpt with
                                                  | none =>
                                                    dsimp -zeta -zetaDelta only
                                                    refine ⟨hko_dl0, hko_dl, haUnlic_sound ko.chargeUnlicS hko_ch, ?_⟩
                                                    rw [SInt.toReal_zero]; intro h0; rcases h0 with h0 | h0 <;> exact False.elim (lt_irrefl 0 h0)
                                                  | some dInS =>
                                                    rw [hgo] at hgapOpt_sound
                                                    rw [hdOpt] at hd_in_unw
                                                    dsimp -zeta -zetaDelta only
                                                    by_cases hlic_if : (wpI.posGuard &&
                                                        (DInterval.add (ptDI002 sigma10DI.lo) oneI).posGuard &&
                                                        SInt.ble SInt.zero ep.Al0S && SInt.ble ep.Al0S ep.AuS &&
                                                        SInt.ble SInt.zero ep.Bl0S && SInt.ble ep.Bl0S ep.BuS) = true
                                                    · rw [ite_eq_left_of_eq_true _ _ (eq_true hlic_if)]
                                                      dsimp -zetaDelta only
                                                      simp only [Bool.and_eq_true] at hlic_if
                                                      rcases hlic_if with ⟨⟨⟨⟨⟨hwp_pg, hwm_pg⟩, _⟩, _⟩, _⟩, _⟩
                                                      obtain ⟨hdl_nn, hdl_le, hch_new, hAc_bound⟩ :=
                                                        gen_box_licPack_sound hP hRneg_mem hRpos_mem hsupp
                                                          hrl_pos hρ hβ hγ hml_pos hm hb0.2 hb1.2 hko_d0 hko_d
                                                          hko_lv hko_ch hko_dl0 hko_dl hgapOpt_sound hwp_pg hwm_pg
                                                      refine ⟨hdl_nn, hdl_le, ?_, ?_⟩
                                                      · rw [SInt.toReal_min]
                                                        refine le_min (haUnlic_sound _ hch_new) (hAc_bound.trans ?_)
                                                        have hstep : ∀ (Ac pC : SInt),
                                                            Ac.toReal - pC.toReal * supportGapDefect P ≤
                                                              (DInterval.sub (ptDI002 Ac)
                                                                (DInterval.mul (ptDI002 pC)
                                                                  (ptDI002 (if SInt.ble SInt.zero pC then
                                                                    SInt.max ko.dlowerBaseS ep.mqLoS else dInS)))).hi.toReal := by
                                                          intro Ac pC
                                                          set dP := if SInt.ble SInt.zero pC then
                                                            SInt.max ko.dlowerBaseS ep.mqLoS else dInS
                                                          have hmul : pC.toReal * dP.toReal ≤ pC.toReal * supportGapDefect P := by
                                                            dsimp [dP]; split_ifs with hp_nn
                                                            · exact mul_le_mul_of_nonneg_left hdl_le (sint_ble_zero hp_nn)
                                                            · have hp_neg : pC.toReal < 0 := by
                                                                by_contra hge
                                                                exact hp_nn ((SInt.ble_iff_toReal_le SInt.zero pC).mpr
                                                                  (by rw [SInt.toReal_zero]; exact not_lt.mp hge))
                                                              exact mul_le_mul_of_nonpos_left hd_in_unw hp_neg.le
                                                          have hdi := (DInterval.mem_sub (ptDI_memG Ac)
                                                            (DInterval.mem_mul (ptDI_memG pC) (ptDI_memG dP))).2
                                                          linarith only [hmul, hdi]
                                                        exact hstep _ _
                                                      · intro _
                                                        obtain ⟨gc, hgcL, hgcR, _, hAl_le, _, _, hBl_le, _⟩ := hgapOpt_sound
                                                        exact ⟨gc, hgcL, hgcR, hAl_le, hBl_le⟩
                                                    · rw [ite_eq_right_of_eq_false _ _ (eq_false hlic_if)]
                                                      dsimp -zetaDelta only
                                                      refine ⟨hko_dl0, hko_dl, haUnlic_sound ko.chargeUnlicS hko_ch, ?_⟩
                                                      rw [SInt.toReal_zero]; intro h0; rcases h0 with h0 | h0 <;> exact False.elim (lt_irrefl 0 h0)
                                              rcases hlic_eq : licQuad with ⟨dlowerS, AS, Al0S, Bl0S⟩
                                              rw [hlic_eq] at hlic_sound
                                              rcases hlic_sound with ⟨hdlower_nn, hdlower_le, hAS_bound, hgap_export⟩
                                              have hdlower_eq : licQuad.1 = dlowerS := congrArg Prod.fst hlic_eq
                                              have hAS_eq : licQuad.2.1 = AS := congrArg (fun p => p.2.1) hlic_eq
                                              -- `ccapRes`:
                                              revert hraw_in
                                              set mkCcapRes : SInt → Option (SInt × SInt) := fun dl =>
                                                match rawInOpt with
                                                | none => some (SInt.zero, capHi)
                                                | some rawInI =>
                                                  let oneSub := DInterval.sub oneI
                                                    (DInterval.divNat (DInterval.mulNat 5 rawInI) (Nat.mul 2 N))
                                                  if !oneSub.nonnegGuard then none
                                                  else
                                                    let phloS := (DInterval.mul (DInterval.ofURat ⟨997, 2500⟩) (ptFA oneSub.lo)).lo
                                                    let numE := DInterval.sub (DInterval.divNat rawInI N)
                                                      (DInterval.divNat (DInterval.mul (ptFA phloS) (ptFA dl)) 6)
                                                    if SInt.blt numE.hi SInt.zero then some (phloS, SInt.negate oneI.hi)
                                                    else
                                                      let ccapE := (DInterval.add (DInterval.ofURat ⟨40974, 100000⟩)
                                                        (DInterval.divPos (ptFA numE.hi) (ptFA rlS))).hi
                                                      some (phloS, SInt.min capHi ccapE)
                                              intro hraw_in
                                              set ccapRes : Option (SInt × SInt) := mkCcapRes dlowerS
                                              have hccap_sound : match ccapRes with
                                                  | none => True
                                                  | some (phloS, ccapS) =>
                                                    0 ≤ phloS.toReal ∧
                                                    gaussianPDFReal 0 1 (H / Real.sqrt (n : ℝ)) ∈ Icc phloS.toReal (2 / 5) ∧
                                                    optimalConstant n ≤ ccapS.toReal := by
                                                have hφ_hi : gaussianPDFReal 0 1 (H / Real.sqrt (n : ℝ)) ≤ 2 / 5 := by
                                                  rw [gaussianPDFReal_normalized_threshold n hn_pos H]
                                                  exact (mul_le_of_le_one_right (gaussianPDFReal_nonneg 0 1 0)
                                                    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))).trans
                                                    certConstPhi0_upper.le
                                                dsimp only [ccapRes, mkCcapRes]
                                                cases hrOpt : rawInOpt with
                                                | none =>
                                                  dsimp only
                                                  rw [SInt.toReal_zero]
                                                  exact ⟨le_rfl, ⟨gaussianPDFReal_nonneg 0 1 _, hφ_hi⟩, hc_hi⟩
                                                | some rawInI =>
                                                  rw [hrOpt] at hraw_in
                                                  obtain ⟨rIn, hrIn_mem, hrIn_25, hr_le⟩ := hraw_in
                                                  dsimp only
                                                  split_ifs with hone_neg hnum_neg
                                                  · trivial
                                                  · exfalso
                                                    simp only [Bool.not_eq_true', Bool.not_eq_false] at hone_neg
                                                    have hone_nn := sint_ble_zero hone_neg
                                                    set oneSub := DInterval.sub oneI
                                                      (DInterval.divNat (DInterval.mulNat 5 rawInI) (Nat.mul 2 N))
                                                    set phloS := (DInterval.mul (DInterval.ofURat ⟨997, 2500⟩) (ptFA oneSub.lo)).lo
                                                    set numE := DInterval.sub (DInterval.divNat rawInI N)
                                                      (DInterval.divNat (DInterval.mul (ptFA phloS) (ptFA dlowerS)) 6)
                                                    have hone_mem : oneSub.mem (1 - 5 * rIn / (2 * (N : ℝ))) := by
                                                      have hm0 := DInterval.mem_sub mem_one_natG
                                                        (DInterval.mem_divNat (DInterval.mem_mulNat 5 hrIn_mem)
                                                          (by simp [Nat.mul_eq]; omega : 1 ≤ Nat.mul 2 N))
                                                      simp only [Nat.mul_eq] at hm0; push_cast at hm0; exact hm0
                                                    have h997 : (DInterval.ofURat ⟨997, 2500⟩).mem (3988 / 10000 : ℝ) := by
                                                      have hm0 := DInterval.mem_ofURat (q := ⟨997, 2500⟩) (by decide)
                                                      simpa [URat.toReal, show (997 : ℝ) / 2500 = 3988 / 10000 by norm_num] using hm0
                                                    have hph_le : phloS.toReal ≤ (3988 / 10000 : ℝ) * (1 - 5 * rIn / (2 * (N : ℝ))) :=
                                                      (DInterval.mem_mul h997 (ptFA_mem oneSub.lo)).1.trans
                                                        (mul_le_mul_of_nonneg_left hone_mem.1 (by norm_num))
                                                    have hexcl := optimalConstant_lt_and_defect_cell_exclusion_of_attains
                                                      hP n hn_pos H hatt hc_ce hNR_pos hNn_real hr_le hrIn_25
                                                      hdlower_nn hdlower_le hrl_pos hρ.1
                                                    have hnum_ge : rIn / (N : ℝ) -
                                                        (3988 / 10000 : ℝ) * (1 - 5 * rIn / (2 * (N : ℝ))) * dlowerS.toReal / 6 ≤
                                                        numE.hi.toReal := by
                                                      have hdi := (DInterval.mem_sub
                                                        (DInterval.mem_divNat hrIn_mem (by omega : 1 ≤ N))
                                                        (DInterval.mem_divNat
                                                          (DInterval.mem_mul (ptFA_mem phloS) (ptFA_mem dlowerS))
                                                          (by decide : 1 ≤ 6))).2
                                                      push_cast at hdi
                                                      have hmul := mul_le_mul_of_nonneg_right hph_le hdlower_nn
                                                      linarith only [hdi, hmul]
                                                    linarith only [sint_blt_neg hnum_neg, hnum_ge, hexcl.1]
                                                  · simp only [Bool.not_eq_true', Bool.not_eq_false] at hone_neg
                                                    have hone_nn := sint_ble_zero hone_neg
                                                    set oneSub := DInterval.sub oneI
                                                      (DInterval.divNat (DInterval.mulNat 5 rawInI) (Nat.mul 2 N))
                                                    set phloS := (DInterval.mul (DInterval.ofURat ⟨997, 2500⟩) (ptFA oneSub.lo)).lo
                                                    set numE := DInterval.sub (DInterval.divNat rawInI N)
                                                      (DInterval.divNat (DInterval.mul (ptFA phloS) (ptFA dlowerS)) 6)
                                                    have hone_mem : oneSub.mem (1 - 5 * rIn / (2 * (N : ℝ))) := by
                                                      have hm0 := DInterval.mem_sub mem_one_natG
                                                        (DInterval.mem_divNat (DInterval.mem_mulNat 5 hrIn_mem)
                                                          (by simp [Nat.mul_eq]; omega : 1 ≤ Nat.mul 2 N))
                                                      simp only [Nat.mul_eq] at hm0; push_cast at hm0; exact hm0
                                                    have h997 : (DInterval.ofURat ⟨997, 2500⟩).mem (997 / 2500 : ℝ) := by
                                                      simpa [URat.toReal] using DInterval.mem_ofURat (q := ⟨997, 2500⟩) (by decide)
                                                    have hph_nn : 0 ≤ phloS.toReal :=
                                                      mul_ofURat_pt_lo_nonneg ⟨997, 2500⟩ hone_nn
                                                    have hph_le : phloS.toReal ≤ (997 / 2500 : ℝ) * (1 - 5 * rIn / (2 * (N : ℝ))) :=
                                                      (DInterval.mem_mul h997 (ptFA_mem oneSub.lo)).1.trans
                                                        (mul_le_mul_of_nonneg_left hone_mem.1 (by norm_num))
                                                    -- Phase lower bound via `conservation_feedback_values_of_attains` at `T = rIn` or `rIn + ε`:
                                                    -- Note: `1 - 5 * rIn / (2 * N) ≤ exp(-H^2 / (2 * n))` holds for `≤ rIn` directly!
                                                    have hφ_lo : phloS.toReal ≤ gaussianPDFReal 0 1 (H / Real.sqrt (n : ℝ)) := by
                                                      rw [gaussianPDFReal_normalized_threshold n hn_pos H]
                                                      have hcons := conservation_positive_identity_of_attains hP n hn_pos H hatt
                                                      have hw_nn : 0 ≤ H ^ 2 / (2 * (n : ℝ)) := by positivity
                                                      have h1m_exp : 0 ≤ 1 - Real.exp (-(H ^ 2 / (2 * (n : ℝ)))) :=
                                                        sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hw_nn))
                                                      have he_nn : 0 ≤ (n : ℝ) * (optimalConstant n - esseenConstant) * thirdAbsoluteMoment P :=
                                                        mul_nonneg (mul_nonneg hnR_pos.le (sub_nonneg.mpr hc_ce)) hP.thirdAbsoluteMoment_pos.le
                                                      have hd_nn : 0 ≤ (n : ℝ) * gaussianPDFReal 0 1 0 *
                                                          Real.exp (-(H ^ 2 / (2 * (n : ℝ)))) * supportGapDefect P / 6 := by
                                                        positivity [gaussianPDFReal_nonneg 0 1 0, hP.supportGapDefect_nonneg]
                                                      have hl_nn : 0 ≤ (n : ℝ) * Real.sqrt (n : ℝ) * contactGapL P n H := by
                                                        positivity [hP.contactGapL_nonneg n H]
                                                      have hce_gt : (2 / 5 : ℝ) < esseenConstant := by linarith only [certConstCE_lower]
                                                      have h25_le : (2 / 5 : ℝ) * (n : ℝ) * (1 - Real.exp (-(H ^ 2 / (2 * (n : ℝ))))) ≤ rIn := by
                                                        have hce_rho : (2 / 5 : ℝ) ≤ esseenConstant * thirdAbsoluteMoment P := by
                                                          nlinarith only [hce_gt, hP.thirdAbsoluteMoment_ge_one]
                                                        have hm_ce := mul_le_mul_of_nonneg_right
                                                          (mul_le_mul_of_nonneg_left hce_rho hnR_pos.le) h1m_exp
                                                        linarith only [hcons, hr_le, he_nn, hd_nn, hl_nn, hm_ce,
                                                          show (n : ℝ) * (esseenConstant * thirdAbsoluteMoment P) *
                                                            (1 - Real.exp (-(H ^ 2 / (2 * (n : ℝ))))) =
                                                            (n : ℝ) * esseenConstant * thirdAbsoluteMoment P *
                                                            (1 - Real.exp (-(H ^ 2 / (2 * (n : ℝ))))) by ring]
                                                      have hr_nn : 0 ≤ rIn := (mul_nonneg (by positivity) h1m_exp).trans h25_le
                                                      have hexp_fl : 1 - 5 * rIn / (2 * (N : ℝ)) ≤ Real.exp (-(H ^ 2 / (2 * (n : ℝ)))) := by
                                                        have h1 : 1 - Real.exp (-(H ^ 2 / (2 * (n : ℝ)))) ≤ 5 * rIn / (2 * (n : ℝ)) := by
                                                          rw [le_div_iff₀ (by positivity)]; linarith only [h25_le]
                                                        have h2 : 5 * rIn / (2 * (n : ℝ)) ≤ 5 * rIn / (2 * (N : ℝ)) :=
                                                          div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith only [hNn_real])
                                                        linarith only [h1, h2]
                                                      have h1m5_nn : 0 ≤ 1 - 5 * rIn / (2 * (N : ℝ)) := by
                                                        have hle1 : 5 * rIn / (2 * (N : ℝ)) ≤ 1 := by
                                                          rw [div_le_one (by positivity)]; linarith only [hrIn_25]
                                                        linarith only [hle1]
                                                      exact hph_le.trans (mul_le_mul phi0_gt_997_div_2500.le hexp_fl h1m5_nn
                                                        (gaussianPDFReal_nonneg 0 1 0))
                                                    have hexcl := optimalConstant_lt_and_defect_cell_exclusion_of_attains
                                                      hP n hn_pos H hatt hc_ce hNR_pos hNn_real hr_le hrIn_25
                                                      hdlower_nn hdlower_le hrl_pos hρ.1
                                                    have hnum_ge : rIn / (N : ℝ) -
                                                        (3988 / 10000 : ℝ) * (1 - 5 * rIn / (2 * (N : ℝ))) * dlowerS.toReal / 6 ≤
                                                        numE.hi.toReal := by
                                                      have hdi := (DInterval.mem_sub
                                                        (DInterval.mem_divNat hrIn_mem (by omega : 1 ≤ N))
                                                        (DInterval.mem_divNat
                                                          (DInterval.mem_mul (ptFA_mem phloS) (ptFA_mem dlowerS))
                                                          (by decide : 1 ≤ 6))).2
                                                      push_cast at hdi
                                                      have hph_le' : phloS.toReal ≤ (3988 / 10000 : ℝ) * (1 - 5 * rIn / (2 * (N : ℝ))) := by
                                                        simpa [show (3988 : ℝ) / 10000 = 997 / 2500 by norm_num] using hph_le
                                                      have hmul := mul_le_mul_of_nonneg_right hph_le' hdlower_nn
                                                      linarith only [hdi, hmul]
                                                    dsimp only
                                                    rw [SInt.toReal_min]
                                                    refine ⟨hph_nn, ⟨hφ_lo, hφ_hi⟩, le_min hc_hi ?_⟩
                                                    have hccap_di := (DInterval.mem_add mem_40974_uratG
                                                      (DInterval.mem_divPos ((DInterval.posGuard_iff (ptFA rlS)).mpr hrl_pos)
                                                        (ptFA_mem numE.hi) (ptFA_mem rlS))).2
                                                    have hdiv_le := div_le_div_of_nonneg_right hnum_ge hrl_pos.le
                                                    linarith only [hexcl.2, hdiv_le, hccap_di]
                                              refine step_optPair_matchEvalBox (y := ccapRes)
                                                (congrArg mkCcapRes hdlower_eq) fun phloS ccapS hccap => ?_
                                              rw [hccap] at hccap_sound
                                              rcases hccap_sound with ⟨hphlo_nn, hφ_mem, hc_le_ccap⟩
                                              refine step_ite_matchEvalBox (c2 := SInt.blt ccapS c0Lo) rfl
                                                (fun hccap_emp => ?_) (fun _ => ?_)
                                              · dsimp -zetaDelta only
                                                linarith only [(SInt.blt_iff_toReal_lt _ _).mp hccap_emp, hc_lo, hc_le_ccap]
                                              · -- `qExtraOpt`:
                                                  revert hraw_in hd_in hd_in_unw
                                                  set qExtraOpt : Option SInt :=
                                                    match rawInOpt, dInOpt with
                                                    | some rawInI, some dInS =>
                                                      let oneSub := DInterval.sub oneI
                                                        (DInterval.divNat (DInterval.mulNat 5 rawInI) (Nat.mul 2 N))
                                                      let ceTerm := DInterval.sub
                                                        (DInterval.mul (DInterval.ofURat ⟨4095, 10000⟩) (ptFA rlS))
                                                        (DInterval.divNat (ptFA dInS) 15)
                                                      if oneSub.posGuard && ceTerm.posGuard then
                                                        some (DInterval.divNat (DInterval.mul (ptFA oneSub.lo) (ptFA ceTerm.lo)) 2).lo
                                                      else none
                                                    | _, _ => some SInt.zero
                                                  intro hd_in hd_in_unw hraw_in
                                                  have hqExtra_sound : match qExtraOpt with
                                                      | none => True
                                                      | some qExtraS =>
                                                        (conservationRemainder P n H (optimalConstant n) <
                                                          (n : ℝ) * optimalConstant n * thirdAbsoluteMoment P →
                                                          (n : ℝ) * (optimalConstant n - esseenConstant) * thirdAbsoluteMoment P +
                                                            (997 / 15000 : ℝ) * (n : ℝ) * supportGapDefect P ≤
                                                            conservationRemainder P n H (optimalConstant n) -
                                                              qExtraS.toReal * H ^ 2) := by
                                                    dsimp only [qExtraOpt]
                                                    cases hrOpt : rawInOpt with
                                                    | none =>
                                                      dsimp only
                                                      rw [SInt.toReal_zero, zero_mul, sub_zero]
                                                      intro hfirst
                                                      have hpp := conservation_phase_price_of_attains hP n hn_pos H hatt hfirst
                                                      have hkap := mul_le_mul_of_nonneg_right
                                                        (mul_le_mul_of_nonneg_left certConstKappa_lower.le hnR_pos.le)
                                                        hP.supportGapDefect_nonneg
                                                      have hL_nn : 0 ≤ (n : ℝ) * Real.sqrt (n : ℝ) * contactGapL P n H := by
                                                        positivity [hP.contactGapL_nonneg n H]
                                                      linarith only [hpp, hkap, hL_nn]
                                                    | some rawInI =>
                                                      cases hdOpt : dInOpt with
                                                      | none =>
                                                        dsimp only
                                                        rw [SInt.toReal_zero, zero_mul, sub_zero]
                                                        intro hfirst
                                                        have hpp := conservation_phase_price_of_attains hP n hn_pos H hatt hfirst
                                                        have hkap := mul_le_mul_of_nonneg_right
                                                          (mul_le_mul_of_nonneg_left certConstKappa_lower.le hnR_pos.le)
                                                          hP.supportGapDefect_nonneg
                                                        have hL_nn : 0 ≤ (n : ℝ) * Real.sqrt (n : ℝ) * contactGapL P n H := by
                                                          positivity [hP.contactGapL_nonneg n H]
                                                        linarith only [hpp, hkap, hL_nn]
                                                      | some dInS =>
                                                        rw [hrOpt] at hraw_in; rw [hdOpt] at hd_in
                                                        obtain ⟨rIn, hrIn_mem, hrIn_25, hr_le⟩ := hraw_in
                                                        dsimp only
                                                        split_ifs with hqe_pg
                                                        · rw [Bool.and_eq_true] at hqe_pg
                                                          intro _
                                                          set oneSub := DInterval.sub oneI
                                                            (DInterval.divNat (DInterval.mulNat 5 rawInI) (Nat.mul 2 N))
                                                          set ceTerm := DInterval.sub
                                                            (DInterval.mul (DInterval.ofURat ⟨4095, 10000⟩) (ptFA rlS))
                                                            (DInterval.divNat (ptFA dInS) 15)
                                                          have hone_pos := (DInterval.posGuard_iff oneSub).mp hqe_pg.1
                                                          have hce_pos := (DInterval.posGuard_iff ceTerm).mp hqe_pg.2
                                                          have hone_mem : oneSub.mem (1 - 5 * rIn / (2 * (N : ℝ))) := by
                                                            have hm0 := DInterval.mem_sub mem_one_natG
                                                              (DInterval.mem_divNat (DInterval.mem_mulNat 5 hrIn_mem)
                                                                (by simp [Nat.mul_eq]; omega : 1 ≤ Nat.mul 2 N))
                                                            simp only [Nat.mul_eq] at hm0; push_cast at hm0; exact hm0
                                                          have h4095 : (DInterval.ofURat ⟨4095, 10000⟩).mem (4095 / 10000 : ℝ) := by
                                                            simpa [URat.toReal] using DInterval.mem_ofURat (q := ⟨4095, 10000⟩) (by decide)
                                                          have hce_le : ceTerm.lo.toReal ≤
                                                              (4095 / 10000 : ℝ) * thirdAbsoluteMoment P - dInS.toReal / 15 := by
                                                            have hm0 := (DInterval.mem_sub
                                                              (DInterval.mem_mul h4095 (ptFA_mem rlS))
                                                              (DInterval.mem_divNat (ptFA_mem dInS) (by decide : 1 ≤ 15))).1
                                                            push_cast at hm0
                                                            have hm1 := mul_le_mul_of_nonneg_left hρ.1 (by norm_num : (0 : ℝ) ≤ 4095 / 10000)
                                                            linarith only [hm0, hm1]
                                                          have hqe_le : (DInterval.divNat (DInterval.mul (ptFA oneSub.lo) (ptFA ceTerm.lo)) 2).lo.toReal ≤
                                                              extraPhaseCurvature rIn (N : ℝ) dInS.toReal (thirdAbsoluteMoment P) := by
                                                            unfold extraPhaseCurvature
                                                            have hdi := (DInterval.mem_divNat
                                                              (DInterval.mem_mul (ptFA_mem oneSub.lo) (ptFA_mem ceTerm.lo))
                                                              (by decide : 1 ≤ 2)).1
                                                            push_cast at hdi
                                                            have hmul := mul_le_mul hone_mem.1 hce_le hce_pos.le
                                                              (hone_pos.le.trans hone_mem.1)
                                                            linarith only [hdi, hmul]
                                                          have hqe_pos_act : 0 < extraPhaseCurvature rIn (N : ℝ) dInS.toReal (thirdAbsoluteMoment P) := by
                                                            unfold extraPhaseCurvature
                                                            exact mul_pos (mul_pos (by norm_num) (hone_pos.trans_le hone_mem.1))
                                                              (hce_pos.trans_le hce_le)
                                                          have href_bud := conservation_refined_budget_with_extra_curvature_of_attains
                                                            hP n hn_pos H hatt hc_ce hNR_pos hNn_real hr_le hrIn_25 hd_in hqe_pos_act
                                                          have hL_nn : 0 ≤ (n : ℝ) * Real.sqrt (n : ℝ) * contactGapL P n H := by
                                                            positivity [hP.contactGapL_nonneg n H]
                                                          have hH2_mul := mul_le_mul_of_nonneg_right hqe_le (sq_nonneg H)
                                                          linarith only [href_bud, hL_nn, hH2_mul]
                                                        · trivial
                                                  refine step_opt_matchEvalBox (y := qExtraOpt) rfl fun qExtraS hqe => ?_
                                                  · rw [hqe] at hqExtra_sound
                                                    -- Corner evaluation (`evalOneCorner`, `evalAllCorners`):
                                                    set c40974Hi := (DInterval.ofURat ⟨40974, 100000⟩).hi
                                                    set splitI := DInterval.add (ptFA c40974Hi)
                                                      (DInterval.divNat (ptFA KI.lo) N)
                                                    set glTermS := SInt.min
                                                      (DInterval.divNat (DInterval.mul (ptFA phloS) (ptFA glS)) 2).lo
                                                      (DInterval.divNat (DInterval.mul (DInterval.ofURat ⟨2, 5⟩) (ptFA glS)) 2).lo
                                                    have hgl_term : glTermS.toReal ≤
                                                        thirdSignedMoment P * gaussianPDFReal 0 1 (H / Real.sqrt (n : ℝ)) / 2 := by
                                                      set φ := gaussianPDFReal 0 1 (H / Real.sqrt (n : ℝ))
                                                      have hφ_nn : 0 ≤ φ := gaussianPDFReal_nonneg 0 1 _
                                                      have h25_mem : (DInterval.ofURat ⟨2, 5⟩).mem (2 / 5 : ℝ) := by
                                                        simpa [URat.toReal] using DInterval.mem_ofURat (q := ⟨2, 5⟩) (by decide)
                                                      have h1 := (DInterval.mem_divNat (DInterval.mem_mul (ptFA_mem phloS) (ptFA_mem glS))
                                                        (by decide : 1 ≤ 2)).1
                                                      have h2 := (DInterval.mem_divNat (DInterval.mem_mul h25_mem (ptFA_mem glS))
                                                        (by decide : 1 ≤ 2)).1
                                                      push_cast at h1 h2
                                                      dsimp [glTermS]; rw [SInt.toReal_min]
                                                      have hmin_gl : min (phloS.toReal * glS.toReal / 2) ((2 / 5 : ℝ) * glS.toReal / 2) ≤
                                                          glS.toReal * φ / 2 := by
                                                        by_cases hgl0 : 0 ≤ glS.toReal
                                                        · exact (min_le_left _ _).trans (by nlinarith only [hφ_mem.1, hgl0])
                                                        · exact (min_le_right _ _).trans (by nlinarith only [hφ_mem.2, hgl0])
                                                      exact (min_le_min h1 h2).trans
                                                        (hmin_gl.trans (by nlinarith only [hγ.1, hφ_nn]))
                                                    -- Helper proving `evalAllCorners kfS sfS = some (pv, pb)` bounds `conservationRemainder` and budget:
                                                    let mkEvalAllCorners := evalBoxAllCorners N KI splitI c40974Hi
                                                      c0Lo ccapS phloS rlS glTermS qExtraS
                                                      ko.kLoS ko.kHiS ko.uloS ko.uhiS
                                                    let evalAllCorners := mkEvalAllCorners AS
                                                    have hevalAll_sound : ∀ (kfS sfS pv pb : SInt),
                                                        0 ≤ sfS.toReal →
                                                        |fourierRemainderE P n H| ≤ kfS.toReal + sfS.toReal * |H| →
                                                        evalAllCorners kfS sfS = some (pv, pb) →
                                                        conservationRemainder P n H (optimalConstant n) ≤ pv.toReal ∧
                                                        ∃ α_ch β_ch : ℝ,
                                                          α_ch + β_ch * optimalConstant n ≤
                                                            (n : ℝ) * (optimalConstant n - esseenConstant) * thirdAbsoluteMoment P ∧
                                                          conservationRemainder P n H (optimalConstant n) -
                                                            qExtraS.toReal * H ^ 2 - (α_ch + β_ch * optimalConstant n) ≤ pb.toReal :=
                                                      fun _ _ _ _ hsf_nn hf_pair hevA =>
                                                        evalBoxAllCorners_sound hN25 hNn hc_ce hc0_pos hc_lo hc_le_ccap
                                                          hK_lo_nn hK_lo_exc hrl_pos hρ.1 hphlo_nn hφ_mem hk1_mem hu_mem
                                                          hAS_bound hgl_term hsf_nn hf_pair hevA
                                                    refine step_optPair_matchEvalBox (y := evalAllCorners kfHi slopeHi)
                                                      (congrArg (fun a => mkEvalAllCorners a kfHi slopeHi) hAS_eq)
                                                      fun pvBase pbBase hevBase => ?_
                                                    obtain ⟨hraw_base, hbud_base⟩ :=
                                                      hevalAll_sound kfHi slopeHi pvBase pbBase hsl_nn hf_base hevBase
                                                    revert hpf_sound
                                                    set mkPvpb : SInt → SInt × SInt := fun aS =>
                                                      match pfOpt with
                                                      | none => (pvBase, pbBase)
                                                      | some (pfKf, pfSf) =>
                                                        match mkEvalAllCorners aS pfKf pfSf with
                                                        | some (pvP, pbP) => (SInt.min pvBase pvP, SInt.min pbBase pbP)
                                                        | none => (pvBase, pbBase)
                                                    intro hpf_sound
                                                    set pvpbFinal : SInt × SInt := mkPvpb AS
                                                    have hfinal_sound :
                                                        conservationRemainder P n H (optimalConstant n) ≤ pvpbFinal.1.toReal ∧
                                                        ∃ α_ch β_ch : ℝ,
                                                          α_ch + β_ch * optimalConstant n ≤
                                                            (n : ℝ) * (optimalConstant n - esseenConstant) * thirdAbsoluteMoment P ∧
                                                          conservationRemainder P n H (optimalConstant n) -
                                                            qExtraS.toReal * H ^ 2 - (α_ch + β_ch * optimalConstant n) ≤
                                                            pvpbFinal.2.toReal := by
                                                      dsimp only [pvpbFinal, mkPvpb]
                                                      cases hpfo : pfOpt with
                                                      | none => exact ⟨hraw_base, hbud_base⟩
                                                      | some pfPair =>
                                                        rcases pfPair with ⟨pfKf, pfSf⟩
                                                        rw [hpfo] at hpf_sound
                                                        dsimp -zeta -zetaDelta only
                                                        cases hevP : mkEvalAllCorners AS pfKf pfSf with
                                                        | none =>
                                                          simpa -zeta -zetaDelta only [hevP] using
                                                            (⟨hraw_base, hbud_base⟩ : _ ∧ _)
                                                        | some pvpbP =>
                                                          rcases pvpbP with ⟨pvP, pbP⟩
                                                          obtain ⟨hraw_P, hbud_P⟩ :=
                                                            hevalAll_sound pfKf pfSf pvP pbP hpf_sound.1 hpf_sound.2 hevP
                                                          have hgoal_min :
                                                              conservationRemainder P n H (optimalConstant n) ≤
                                                                (SInt.min pvBase pvP).toReal ∧
                                                              ∃ α_ch β_ch : ℝ,
                                                                α_ch + β_ch * optimalConstant n ≤
                                                                  (n : ℝ) * (optimalConstant n - esseenConstant) * thirdAbsoluteMoment P ∧
                                                                conservationRemainder P n H (optimalConstant n) -
                                                                  qExtraS.toReal * H ^ 2 - (α_ch + β_ch * optimalConstant n) ≤
                                                                  (SInt.min pbBase pbP).toReal := by
                                                            rw [SInt.toReal_min, SInt.toReal_min]
                                                            refine ⟨le_min hraw_base hraw_P, ?_⟩
                                                            rcases le_total pbBase.toReal pbP.toReal with hle | hge
                                                            · rw [min_eq_left hle]; exact hbud_base
                                                            · rw [min_eq_right hge]; exact hbud_P
                                                          simpa -zeta -zetaDelta only [hevP] using hgoal_min
                                                    rcases hpvpb_eq : pvpbFinal with ⟨peakVal, peakBud⟩
                                                    rw [hpvpb_eq] at hfinal_sound
                                                    have hpvpb_goal : mkPvpb licQuad.2.1 = (peakVal, peakBud) :=
                                                      (congrArg mkPvpb hAS_eq).trans hpvpb_eq
                                                    obtain ⟨hraw_peak, α_ch, β_ch, hch_le_exc, hbud_peak⟩ := hfinal_sound
                                                    set licBoundLo :=
                                                      (DInterval.mulNat N (DInterval.mul (ptFA c0Lo) (ptFA rlS))).lo
                                                    refine step_pvpb_matchEvalBox hpvpb_goal hlic_eq
                                                      (fun hemp_bud => ?_) (fun _ => ?_)
                                                    · rw [Bool.and_eq_true] at hemp_bud
                                                      have hpb_neg := sint_blt_neg hemp_bud.1
                                                      have hpv_lt := (SInt.blt_iff_toReal_lt _ _).mp hemp_bud.2
                                                      have hlic_le : licBoundLo.toReal ≤
                                                          (n : ℝ) * optimalConstant n * thirdAbsoluteMoment P := by
                                                        have hm := (DInterval.mem_mulNat N
                                                          (DInterval.mem_mul (ptFA_mem c0Lo) (ptFA_mem rlS))).1
                                                        have h1 : c0Lo.toReal * rlS.toReal ≤
                                                            optimalConstant n * thirdAbsoluteMoment P :=
                                                          mul_le_mul hc_lo hρ.1 hrl_pos.le (hc0_pos.le.trans hc_lo)
                                                        have h2 := mul_le_mul hNn_real h1 (mul_nonneg hc0_pos.le hrl_pos.le) hnR_pos.le
                                                        linarith only [hm, h2,
                                                          show (n : ℝ) * (optimalConstant n * thirdAbsoluteMoment P) =
                                                            (n : ℝ) * optimalConstant n * thirdAbsoluteMoment P by ring]
                                                      have hfirst : conservationRemainder P n H (optimalConstant n) <
                                                          (n : ℝ) * optimalConstant n * thirdAbsoluteMoment P :=
                                                        (hraw_peak.trans_lt hpv_lt).trans_le hlic_le
                                                      have hbud_ge := hqExtra_sound hfirst
                                                      have hD_term_nn : 0 ≤ (997 / 15000 : ℝ) * (n : ℝ) * supportGapDefect P := by
                                                        positivity [hP.supportGapDefect_nonneg]
                                                      linarith only [hpb_neg, hbud_peak, hch_le_exc, hbud_ge, hD_term_nn]
                                                    · dsimp -zetaDelta only
                                                      refine ⟨hraw_peak, ?_, hpb, hρ, hM4_Mc, hM5_etac, hgap_export⟩
                                                      intro hraw_25
                                                      have hce_gt : (2 / 5 : ℝ) < esseenConstant := by linarith only [certConstCE_lower]
                                                      have hfirst : conservationRemainder P n H (optimalConstant n) <
                                                          (n : ℝ) * optimalConstant n * thirdAbsoluteMoment P := by
                                                        have h1 : (2 / 5 : ℝ) * (N : ℝ) ≤ (2 / 5 : ℝ) * (n : ℝ) := by linarith only [hNn_real]
                                                        have h2 : (2 / 5 : ℝ) * (n : ℝ) < (n : ℝ) * esseenConstant := by nlinarith only [hnR_pos, hce_gt]
                                                        have h3 : (n : ℝ) * esseenConstant ≤
                                                            (n : ℝ) * optimalConstant n * thirdAbsoluteMoment P := by
                                                          have hcρ : esseenConstant ≤ optimalConstant n * thirdAbsoluteMoment P := by
                                                            have hes_nn : 0 ≤ esseenConstant := by linarith only [hce_gt]
                                                            nlinarith only [hc_ce, hP.thirdAbsoluteMoment_ge_one, hes_nn]
                                                          have hm := mul_le_mul_of_nonneg_left hcρ hnR_pos.le
                                                          linarith only [hm]
                                                        linarith only [hraw_peak, hraw_25, h1, h2, h3]
                                                      have hbud_ge := hqExtra_sound hfirst
                                                      have h997_le : (997 / 15000 : ℝ) * (n : ℝ) * supportGapDefect P ≤
                                                          peakBud.toReal := by
                                                        linarith only [hbud_ge, hch_le_exc, hbud_peak]
                                                      have hfac_mem : (DInterval.ofURat ⟨15000, Nat.mul 997 N⟩).mem
                                                          (15000 / (997 * (N : ℝ))) := by
                                                        have hm := DInterval.mem_ofURat (q := ⟨15000, Nat.mul 997 N⟩)
                                                          (by dsimp [URat.valid, Nat.mul]; exact Nat.ble_eq_true_of_le (by omega))
                                                        unfold URat.toReal at hm
                                                        simp only [Nat.mul_eq] at hm; push_cast at hm; exact hm
                                                      have hd_di := (DInterval.mem_mul hfac_mem (ptFA_mem peakBud)).2
                                                      have hND_le : (n : ℝ) * supportGapDefect P ≤
                                                          (N : ℝ) * ((15000 / (997 * (N : ℝ))) * peakBud.toReal) := by
                                                        have hid : (N : ℝ) * ((15000 / (997 * (N : ℝ))) * peakBud.toReal) =
                                                            (15000 / 997 : ℝ) * peakBud.toReal := by
                                                          field_simp [hNR_pos.ne']
                                                        rw [hid]
                                                        linarith only [h997_le]
                                                      exact hND_le.trans (mul_le_mul_of_nonneg_left hd_di hNR_pos.le)
                                          · simp only [haU, Bool.not_false, ↓reduceIte]
                                        · simp only [hdenU, Bool.not_false, ↓reduceIte]
                        · simp only [hdenRB, Bool.not_false, ↓reduceIte]
                    · simp only [hplpu_open, Bool.not_false, ↓reduceIte]
                · simp only [hdenHk_ok, Bool.not_false, ↓reduceIte]
              · simp only [hhk_pos, Bool.not_false, ↓reduceIte]
    · simp only [hg1, Bool.not_false, ↓reduceIte]
  · simp only [hg0, Bool.not_false, ↓reduceIte]

/-- Soundness of `evalFiniteBox4DI` on an attaining maximizer `(P, H)` at `n ≥ N`. -/
theorem evalFiniteBox4DI_sound
    {N n : Nat} {KI RnegI RposI RmaxI : DInterval} {c0Lo capHi : SInt}
    {rawInOpt : Option DInterval} {dInOpt : Option SInt} {box : Box4}
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hNn : N ≤ n) {H : ℝ}
    (hatt : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n)
    (hc_ce : esseenConstant ≤ optimalConstant n)
    {K rNegTrue rPosTrue : ℝ}
    (hK_mem : KI.mem K)
    (hK_exc : K ≤ (n : ℝ) * (optimalConstant n - esseenConstant))
    (hc_lo : c0Lo.toReal ≤ optimalConstant n)
    (hc_hi : optimalConstant n ≤ capHi.toReal)
    (hRneg_mem : RnegI.mem rNegTrue) (hRpos_mem : RposI.mem rPosTrue)
    (hRmax_mem : RmaxI.mem (max rNegTrue rPosTrue))
    (hsupp : ∀ᵐ x ∂(P : Measure ℝ), x ∈ Icc (-rNegTrue) rPosTrue)
    (hraw_in : RawInSound N n P H rawInOpt)
    (hd_in : DInSound N n P dInOpt)
    (hmem : box.mem (thirdAbsoluteMoment P) (signedSecondMoment P)
      (thirdSignedMoment P) (halfAbsMean P)) :
    match evalFiniteBox4DI N KI RnegI RposI RmaxI c0Lo capHi rawInOpt dInOpt box with
    | .fail => True
    | .empty => False
    | .ok info =>
      conservationRemainder P n H (optimalConstant n) ≤ info.rawHi.toReal ∧
      (info.rawHi.toReal ≤ (2 / 5 : ℝ) * (N : ℝ) →
        (n : ℝ) * supportGapDefect P ≤ (N : ℝ) * info.dHi.toReal) ∧
      (P : Measure ℝ).real (Ioi 0) ∈ Icc info.plS.toReal info.puS.toReal ∧
      thirdAbsoluteMoment P ∈ Icc info.rlS.toReal info.ruS.toReal ∧
      fourthMoment P ≤ info.McS.toReal ∧
      fifthAbsoluteMoment P ≤ info.etacS.toReal ∧
      (0 < info.Al0S.toReal ∨ 0 < info.Bl0S.toReal →
        ∃ g : BoundedSupportGap P, g.left < 0 ∧ 0 < g.right ∧
          info.Al0S.toReal ≤ -g.left ∧ info.Bl0S.toReal ≤ g.right) :=
  evalFiniteBox4DIWithHCap_sound (hcCapSOpt := none) hP hNn hatt hc_ce hK_mem hK_exc hc_lo hc_hi
    hRneg_mem hRpos_mem hRmax_mem hsupp hraw_in hd_in trivial hmem

private theorem uratFiveLeTwoN_sound {r : URat} {N : Nat}
    (hr : r.valid = true) (h : uratFiveLeTwoN r N = true) :
    r.toReal ≤ (2 / 5 : ℝ) * (N : ℝ) := by
  unfold uratFiveLeTwoN at h
  have hnat := Nat.le_of_ble_eq_true h
  have hreal : 5 * (r.num : ℝ) ≤ 2 * (N : ℝ) * (r.den : ℝ) := by
    have h0 : ((Nat.mul 5 r.num : ℕ) : ℝ) ≤
        ((Nat.mul (Nat.mul 2 N) r.den : ℕ) : ℝ) := by exact_mod_cast hnat
    simp only [Nat.mul_eq] at h0; push_cast at h0; exact h0
  have hden := r.den_pos_of_valid hr
  unfold URat.toReal
  rw [div_le_iff₀ hden]
  linarith only [hreal]

private theorem checkFiniteInitTreeWithHCap_sound
    {N n : Nat} {KI RnegI RposI RmaxI : DInterval} {c0Lo capHi : SInt}
    {rawInOpt : Option DInterval} {dInOpt hcCapSOpt : Option SInt}
    {rawTargetS dTargetS : SInt}
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hNn : N ≤ n) {H : ℝ}
    (hatt : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n)
    (hc_ce : esseenConstant ≤ optimalConstant n)
    {K rNegTrue rPosTrue : ℝ}
    (hK_mem : KI.mem K)
    (hK_exc : K ≤ (n : ℝ) * (optimalConstant n - esseenConstant))
    (hc_lo : c0Lo.toReal ≤ optimalConstant n)
    (hc_hi : optimalConstant n ≤ capHi.toReal)
    (hRneg_mem : RnegI.mem rNegTrue) (hRpos_mem : RposI.mem rPosTrue)
    (hRmax_mem : RmaxI.mem (max rNegTrue rPosTrue))
    (hsupp : ∀ᵐ x ∂(P : Measure ℝ), x ∈ Icc (-rNegTrue) rPosTrue)
    (hraw_in : RawInSound N n P H rawInOpt)
    (hd_in : DInSound N n P dInOpt)
    (hhc_cap : HcCapSSound P n hcCapSOpt)
    (hraw_25 : rawTargetS.toReal ≤ (2 / 5 : ℝ) * (N : ℝ)) :
    ∀ (tr : FiniteInitTree4) {box : Box4},
      box.mem (thirdAbsoluteMoment P) (signedSecondMoment P)
        (thirdSignedMoment P) (halfAbsMean P) →
      checkFiniteInitTreeWithHCap N KI RnegI RposI RmaxI c0Lo capHi rawInOpt dInOpt hcCapSOpt
        rawTargetS dTargetS box tr = true →
      conservationRemainder P n H (optimalConstant n) ≤ rawTargetS.toReal ∧
        (n : ℝ) * supportGapDefect P ≤ (N : ℝ) * dTargetS.toReal
  | .leafEmpty, box, hmem, htr => by
      unfold checkFiniteInitTreeWithHCap at htr
      have hev := evalFiniteBox4DIWithHCap_sound hP hNn hatt hc_ce hK_mem hK_exc hc_lo hc_hi
        hRneg_mem hRpos_mem hRmax_mem hsupp hraw_in hd_in hhc_cap hmem
      cases hres : evalFiniteBox4DIWithHCap N KI RnegI RposI RmaxI c0Lo capHi rawInOpt dInOpt hcCapSOpt box <;>
        simp [hres] at htr hev
  | .leafOk, box, hmem, htr => by
      unfold checkFiniteInitTreeWithHCap at htr
      have hev := evalFiniteBox4DIWithHCap_sound hP hNn hatt hc_ce hK_mem hK_exc hc_lo hc_hi
        hRneg_mem hRpos_mem hRmax_mem hsupp hraw_in hd_in hhc_cap hmem
      cases hres : evalFiniteBox4DIWithHCap N KI RnegI RposI RmaxI c0Lo capHi rawInOpt dInOpt hcCapSOpt box with
      | fail => simp [hres] at htr
      | empty => rw [hres] at hev; exact False.elim hev
      | ok info =>
        rw [hres] at htr hev
        rw [Bool.and_eq_true] at htr
        have hr_le := (SInt.ble_iff_toReal_le _ _).mp htr.1
        have hd_le := (SInt.ble_iff_toReal_le _ _).mp htr.2
        exact ⟨hev.1.trans hr_le,
          (hev.2.1 (hr_le.trans hraw_25)).trans
            (mul_le_mul_of_nonneg_left hd_le (Nat.cast_nonneg N))⟩
  | .split axis mid left right, box, hmem, htr => by
      unfold checkFiniteInitTreeWithHCap at htr
      cases hsp : box.splitAt axis mid with
      | none => simp [hsp] at htr
      | some lr =>
        rcases lr with ⟨bL, bR⟩
        rw [hsp, Bool.and_eq_true] at htr
        rcases Box4.splitAt_sound hsp hmem with hmL | hmR
        · exact checkFiniteInitTreeWithHCap_sound hP hNn hatt hc_ce hK_mem hK_exc hc_lo hc_hi
            hRneg_mem hRpos_mem hRmax_mem hsupp hraw_in hd_in hhc_cap hraw_25 left hmL htr.1
        · exact checkFiniteInitTreeWithHCap_sound hP hNn hatt hc_ce hK_mem hK_exc hc_lo hc_hi
            hRneg_mem hRpos_mem hRmax_mem hsupp hraw_in hd_in hhc_cap hraw_25 right hmR htr.2

private theorem lookupPanelExport_valid {j : Nat} {panelExports : List (Nat × PanelBoxExport)}
    {e : PanelBoxExport}
    (hall : panelExports.all (fun (k, ex) => Nat.blt k 100 && ex.valid) = true)
    (hlk : lookupPanelExport j panelExports = some e) :
    e.valid = true := by
  induction panelExports with
  | nil => cases hlk
  | cons hd rest ih =>
    rcases hd with ⟨k, ex⟩
    simp only [List.all_cons, Bool.and_eq_true] at hall
    unfold lookupPanelExport at hlk
    by_cases hbeq : Nat.beq k j = true
    · simp only [hbeq, ↓reduceIte, Option.some.injEq] at hlk
      subst hlk; exact hall.1.2
    · simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hlk
      exact ih hall.2 hlk

private theorem checkLeafAgainstPanelExportsAux_sound :
    ∀ (rem cur : Nat) {info : FiniteBoxInfo} {panelExports : List (Nat × PanelBoxExport)}
      {j : Nat} {p : ℝ},
      cur ≤ j → j ≤ cur + rem →
      p ∈ Icc info.plS.toReal info.puS.toReal →
      p ∈ Icc ((j : ℝ) / 100) (((j + 1 : ℕ) : ℝ) / 100) →
      checkLeafAgainstPanelExportsAux cur rem info panelExports = true →
      ∃ e : PanelBoxExport,
        lookupPanelExport j panelExports = some e ∧
        info.rawHi.toReal ≤ (DInterval.ofURat e.rawHi).lo.toReal ∧
        info.dHi.toReal ≤ (DInterval.ofURat e.dHi).lo.toReal ∧
        (DInterval.ofURat e.alLo).hi.toReal ≤ info.Al0S.toReal ∧
        (DInterval.ofURat e.blLo).hi.toReal ≤ info.Bl0S.toReal ∧
        (DInterval.ofURat e.rlLo).hi.toReal ≤ info.rlS.toReal ∧
        info.ruS.toReal ≤ (DInterval.ofURat e.ruHi).lo.toReal ∧
        info.McS.toReal ≤ (DInterval.ofURat e.McHi).lo.toReal ∧
        info.etacS.toReal ≤ (DInterval.ofURat e.etacHi).lo.toReal
  | rem, cur, info, panelExports, j, p, hcur, hjrem, hp_info, hp_j, hchk => by
      unfold checkLeafAgainstPanelExportsAux at hchk
      rw [Bool.and_eq_true] at hchk
      rcases eq_or_lt_of_le hcur with rfl | hlt
      · -- `j = cur`: `disjoint` cannot hold!
        have hpLo : (DInterval.ofURat ⟨cur, 100⟩).lo.toReal ≤ (cur : ℝ) / 100 := by
          simpa [URat.toReal] using (DInterval.mem_ofURat (q := ⟨cur, 100⟩) rfl).1
        have hpHi : ((cur + 1 : ℕ) : ℝ) / 100 ≤ (DInterval.ofURat ⟨Nat.add cur 1, 100⟩).hi.toReal := by
          have hm := (DInterval.mem_ofURat (q := ⟨Nat.add cur 1, 100⟩) rfl).2
          simpa [URat.toReal, Nat.add_eq] using hm
        have hdisj_f : (SInt.blt info.puS (DInterval.ofURat ⟨cur, 100⟩).lo ||
            SInt.blt (DInterval.ofURat ⟨Nat.add cur 1, 100⟩).hi info.plS) = false := by
          cases hd : SInt.blt info.puS (DInterval.ofURat ⟨cur, 100⟩).lo ||
              SInt.blt (DInterval.ofURat ⟨Nat.add cur 1, 100⟩).hi info.plS
          · rfl
          · exfalso
            rw [Bool.or_eq_true] at hd
            rcases hd with hc1 | hc2
            · linarith only [(SInt.blt_iff_toReal_lt _ _).mp hc1, hpLo, hp_info.2, hp_j.1]
            · linarith only [(SInt.blt_iff_toReal_lt _ _).mp hc2, hpHi, hp_info.1, hp_j.2]
        have hok := hchk.1
        rw [hdisj_f] at hok
        simp only [Bool.false_eq_true, ↓reduceIte] at hok
        cases hlk : lookupPanelExport cur panelExports with
        | none => rw [hlk] at hok; cases hok
        | some e =>
          rw [hlk] at hok
          simp only [Bool.and_eq_true] at hok
          rcases hok with ⟨⟨⟨⟨⟨⟨⟨hc1, hc2⟩, hc3⟩, hc4⟩, hc5⟩, hc6⟩, hc7⟩, hc8⟩
          exact ⟨e, rfl,
            (SInt.ble_iff_toReal_le _ _).mp hc1,
            (SInt.ble_iff_toReal_le _ _).mp hc2,
            (SInt.ble_iff_toReal_le _ _).mp hc3,
            (SInt.ble_iff_toReal_le _ _).mp hc4,
            (SInt.ble_iff_toReal_le _ _).mp hc5,
            (SInt.ble_iff_toReal_le _ _).mp hc6,
            (SInt.ble_iff_toReal_le _ _).mp hc7,
            (SInt.ble_iff_toReal_le _ _).mp hc8⟩
      · cases rem with
        | zero => omega
        | succ rem' =>
          exact checkLeafAgainstPanelExportsAux_sound rem' (Nat.add cur 1)
            (by simp [Nat.add_eq]; omega) (by simp [Nat.add_eq]; omega)
            hp_info hp_j hchk.2

private theorem checkFiniteInitExportTreeWithHCap_sound
    {N n : Nat} {KI RnegI RposI RmaxI : DInterval} {c0Lo capHi : SInt}
    {rawInOpt : Option DInterval} {dInOpt hcCapSOpt : Option SInt}
    {rawTargetS dTargetS : SInt} {panelExports : List (Nat × PanelBoxExport)}
    (hall_exp : panelExports.all (fun (k, ex) => Nat.blt k 100 && ex.valid) = true)
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hNn : N ≤ n) {H : ℝ}
    (hatt : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n)
    (hc_ce : esseenConstant ≤ optimalConstant n)
    {K rNegTrue rPosTrue : ℝ}
    (hK_mem : KI.mem K)
    (hK_exc : K ≤ (n : ℝ) * (optimalConstant n - esseenConstant))
    (hc_lo : c0Lo.toReal ≤ optimalConstant n)
    (hc_hi : optimalConstant n ≤ capHi.toReal)
    (hRneg_mem : RnegI.mem rNegTrue) (hRpos_mem : RposI.mem rPosTrue)
    (hRmax_mem : RmaxI.mem (max rNegTrue rPosTrue))
    (hsupp : ∀ᵐ x ∂(P : Measure ℝ), x ∈ Icc (-rNegTrue) rPosTrue)
    (hraw_in : RawInSound N n P H rawInOpt)
    (hd_in : DInSound N n P dInOpt)
    (hhc_cap : HcCapSSound P n hcCapSOpt)
    (hraw_25 : rawTargetS.toReal ≤ (2 / 5 : ℝ) * (N : ℝ)) :
    ∀ (tr : FiniteInitTree4) {box : Box4},
      box.mem (thirdAbsoluteMoment P) (signedSecondMoment P)
        (thirdSignedMoment P) (halfAbsMean P) →
      checkFiniteInitExportTreeWithHCap N KI RnegI RposI RmaxI c0Lo capHi rawInOpt dInOpt hcCapSOpt
        rawTargetS dTargetS panelExports box tr = true →
      conservationRemainder P n H (optimalConstant n) ≤ rawTargetS.toReal ∧
      (n : ℝ) * supportGapDefect P ≤ (N : ℝ) * dTargetS.toReal ∧
      (∀ j : ℕ, j < 100 →
        (P : Measure ℝ).real (Ioi 0) ∈ Icc ((j : ℝ) / 100) (((j + 1 : ℕ) : ℝ) / 100) →
        ∃ e : PanelBoxExport,
          lookupPanelExport j panelExports = some e ∧
          e.valid = true ∧
          conservationRemainder P n H (optimalConstant n) ≤ e.rawHi.toReal ∧
          (n : ℝ) * supportGapDefect P ≤ (N : ℝ) * e.dHi.toReal ∧
          thirdAbsoluteMoment P ∈ Icc e.rlLo.toReal e.ruHi.toReal ∧
          fourthMoment P ≤ e.McHi.toReal ∧
          fifthAbsoluteMoment P ≤ e.etacHi.toReal ∧
          (0 < e.alLo.toReal ∨ 0 < e.blLo.toReal →
            ∃ g : BoundedSupportGap P, g.left < 0 ∧ 0 < g.right ∧
              e.alLo.toReal ≤ -g.left ∧ e.blLo.toReal ≤ g.right))
  | .leafEmpty, box, hmem, htr => by
      unfold checkFiniteInitExportTreeWithHCap at htr
      have hev := evalFiniteBox4DIWithHCap_sound hP hNn hatt hc_ce hK_mem hK_exc hc_lo hc_hi
        hRneg_mem hRpos_mem hRmax_mem hsupp hraw_in hd_in hhc_cap hmem
      cases hres : evalFiniteBox4DIWithHCap N KI RnegI RposI RmaxI c0Lo capHi rawInOpt dInOpt hcCapSOpt box <;>
        simp [hres] at htr hev
  | .leafOk, box, hmem, htr => by
      unfold checkFiniteInitExportTreeWithHCap at htr
      have hev := evalFiniteBox4DIWithHCap_sound hP hNn hatt hc_ce hK_mem hK_exc hc_lo hc_hi
        hRneg_mem hRpos_mem hRmax_mem hsupp hraw_in hd_in hhc_cap hmem
      cases hres : evalFiniteBox4DIWithHCap N KI RnegI RposI RmaxI c0Lo capHi rawInOpt dInOpt hcCapSOpt box with
      | fail => simp [hres] at htr
      | empty => rw [hres] at hev; exact False.elim hev
      | ok info =>
        rw [hres] at htr hev
        simp only [Bool.and_eq_true] at htr
        rcases htr with ⟨⟨hr_b, hd_b⟩, hexp_b⟩
        rcases hev with ⟨hraw_i, hd_i_imp, hpb_i, hρ_i, hM4_i, hM5_i, hgap_i⟩
        have hr_le := (SInt.ble_iff_toReal_le _ _).mp hr_b
        have hd_le := (SInt.ble_iff_toReal_le _ _).mp hd_b
        have hd_i := hd_i_imp (hr_le.trans hraw_25)
        refine ⟨hraw_i.trans hr_le,
          hd_i.trans (mul_le_mul_of_nonneg_left hd_le (Nat.cast_nonneg N)), ?_⟩
        intro j hj hp_j
        obtain ⟨e, hlk, he_r, he_d, he_al, he_bl, he_rl, he_ru, he_Mc, he_et⟩ :=
          checkLeafAgainstPanelExportsAux_sound 99 0 (Nat.zero_le j) (by omega) hpb_i hp_j hexp_b
        have hev_val := lookupPanelExport_valid hall_exp hlk
        have hev_u := hev_val; unfold PanelBoxExport.valid at hev_u
        simp only [Bool.and_eq_true] at hev_u
        rcases hev_u with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hr_v, hd_v⟩, hal_v⟩, hbl_v⟩, hrl_p⟩, hru_p⟩, _⟩, _⟩, hMc_p⟩, het_p⟩
        have hrl_v := URat.valid_of_pos hrl_p
        have hru_v := URat.valid_of_pos hru_p
        have hMc_v := URat.valid_of_pos hMc_p
        have het_v := URat.valid_of_pos het_p
        refine ⟨e, hlk, hev_val,
          hraw_i.trans (he_r.trans (DInterval.mem_ofURat hr_v).1),
          hd_i.trans (mul_le_mul_of_nonneg_left (he_d.trans (DInterval.mem_ofURat hd_v).1) (Nat.cast_nonneg N)),
          ⟨(DInterval.mem_ofURat hrl_v).2.trans (he_rl.trans hρ_i.1),
           hρ_i.2.trans (he_ru.trans (DInterval.mem_ofURat hru_v).1)⟩,
          hM4_i.trans (he_Mc.trans (DInterval.mem_ofURat hMc_v).1),
          hM5_i.trans (he_et.trans (DInterval.mem_ofURat het_v).1), ?_⟩
        intro hal_or_bl
        have hal_le_Al : e.alLo.toReal ≤ info.Al0S.toReal :=
          (DInterval.mem_ofURat hal_v).2.trans he_al
        have hbl_le_Bl : e.blLo.toReal ≤ info.Bl0S.toReal :=
          (DInterval.mem_ofURat hbl_v).2.trans he_bl
        have hpos_i : 0 < info.Al0S.toReal ∨ 0 < info.Bl0S.toReal := by
          rcases hal_or_bl with ha | hb
          · exact Or.inl (ha.trans_le hal_le_Al)
          · exact Or.inr (hb.trans_le hbl_le_Bl)
        obtain ⟨gc, hgcL, hgcR, hAl_g, hBl_g⟩ := hgap_i hpos_i
        exact ⟨gc, hgcL, hgcR, hal_le_Al.trans hAl_g, hbl_le_Bl.trans hBl_g⟩
  | .split axis mid left right, box, hmem, htr => by
      unfold checkFiniteInitExportTreeWithHCap at htr
      cases hsp : box.splitAt axis mid with
      | none => simp [hsp] at htr
      | some lr =>
        rcases lr with ⟨bL, bR⟩
        rw [hsp, Bool.and_eq_true] at htr
        rcases Box4.splitAt_sound hsp hmem with hmL | hmR
        · exact checkFiniteInitExportTreeWithHCap_sound hall_exp hP hNn hatt hc_ce hK_mem hK_exc hc_lo hc_hi
            hRneg_mem hRpos_mem hRmax_mem hsupp hraw_in hd_in hhc_cap hraw_25 left hmL htr.1
        · exact checkFiniteInitExportTreeWithHCap_sound hall_exp hP hNn hatt hc_ce hK_mem hK_exc hc_lo hc_hi
            hRneg_mem hRpos_mem hRmax_mem hsupp hraw_in hd_in hhc_cap hraw_25 right hmR htr.2

private def StageCurSound (N n : Nat) (P : ProbabilityMeasure ℝ) (H : ℝ)
    (curRaw curD : Option URat) : Prop :=
  (match curRaw with
    | none => True
    | some rC => rC.valid = true ∧ rC.toReal ≤ (2 / 5 : ℝ) * (N : ℝ) ∧
        conservationRemainder P n H (optimalConstant n) ≤ rC.toReal) ∧
  (match curD with
    | none => True
    | some dC => dC.valid = true ∧
        (n : ℝ) * supportGapDefect P ≤ (N : ℝ) * dC.toReal)

private def evalOkRawIn (rawIn curRaw : Option URat) (N : Nat) : Option (Option DInterval) :=
  match rawIn, curRaw with
  | none, _ => some none
  | some rIn, some rCur =>
    if rIn.valid && rCur.valid && URat.leVal rCur rIn && uratFiveLeTwoN rIn N then
      some (some (DInterval.ofURat rIn))
    else none
  | some _, none => none

private def evalOkDIn (dIn curD : Option URat) : Option (Option SInt) :=
  match dIn, curD with
  | none, _ => some none
  | some dIn, some dCur =>
    if dIn.valid && dCur.valid && URat.leVal dCur dIn then
      some (some (DInterval.ofURat dIn).hi)
    else none
  | some _, none => none

private def evalNextOpt (cur : Option URat) (tgt : URat) : Option URat :=
  match cur with
  | none => some tgt
  | some c => some (if URat.leVal c tgt then c else tgt)

private theorem evalOkRawIn_sound {N n : Nat} {P : ProbabilityMeasure ℝ} {H : ℝ}
    {rawIn curRaw : Option URat} {rawInOpt : Option DInterval}
    (hcurR : match curRaw with
      | none => True
      | some rC => rC.valid = true ∧ rC.toReal ≤ (2 / 5 : ℝ) * (N : ℝ) ∧
          conservationRemainder P n H (optimalConstant n) ≤ rC.toReal)
    (hokR : evalOkRawIn rawIn curRaw N = some rawInOpt) :
    RawInSound N n P H rawInOpt := by
  unfold evalOkRawIn at hokR
  cases hstR : rawIn with
  | none =>
    rw [hstR] at hokR; injection hokR with hEq; subst hEq; trivial
  | some rIn =>
    rw [hstR] at hokR
    cases hcR : curRaw with
    | none => rw [hcR] at hokR; cases hokR
    | some rCur =>
      rw [hcR] at hokR hcurR
      obtain ⟨hcond, hokR⟩ := guard_pos_eq_some hokR
      injection hokR with hEq; subst hEq
      simp only [Bool.and_eq_true] at hcond
      rcases hcond with ⟨⟨⟨hrIn_v, hrCur_v⟩, hle⟩, hr25⟩
      exact ⟨rIn.toReal, DInterval.mem_ofURat hrIn_v, uratFiveLeTwoN_sound hrIn_v hr25,
        hcurR.2.2.trans (URat.toReal_le_of_leVal hrCur_v hrIn_v hle)⟩

private theorem evalOkDIn_sound {N n : Nat} {P : ProbabilityMeasure ℝ}
    {dIn curD : Option URat} {dInOpt : Option SInt}
    (hcurD : match curD with
      | none => True
      | some dC => dC.valid = true ∧
          (n : ℝ) * supportGapDefect P ≤ (N : ℝ) * dC.toReal)
    (hokD : evalOkDIn dIn curD = some dInOpt) :
    DInSound N n P dInOpt := by
  unfold evalOkDIn at hokD
  cases hstD : dIn with
  | none =>
    rw [hstD] at hokD; injection hokD with hEq; subst hEq; trivial
  | some dInV =>
    rw [hstD] at hokD
    cases hcD : curD with
    | none => rw [hcD] at hokD; cases hokD
    | some dCur =>
      rw [hcD] at hokD hcurD
      obtain ⟨hcond, hokD⟩ := guard_pos_eq_some hokD
      injection hokD with hEq; subst hEq
      simp only [Bool.and_eq_true] at hcond
      rcases hcond with ⟨⟨hdIn_v, hdCur_v⟩, hle⟩
      have hd_le := (URat.toReal_le_of_leVal hdCur_v hdIn_v hle).trans (DInterval.mem_ofURat hdIn_v).2
      exact hcurD.2.trans (mul_le_mul_of_nonneg_left hd_le (Nat.cast_nonneg N))

private theorem checkFiniteInitStageWithHCap_sound
    {N n : Nat} {KI RnegI RposI RmaxI : DInterval} {c0Lo capHi : SInt}
    {hcCapSOpt : Option SInt} {root : Box4} {curRaw curD nextRaw nextD : Option URat}
    {st : FiniteInitStageSpec}
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hNn : N ≤ n) {H : ℝ}
    (hatt : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n)
    (hc_ce : esseenConstant ≤ optimalConstant n)
    {K rNegTrue rPosTrue : ℝ}
    (hK_mem : KI.mem K)
    (hK_exc : K ≤ (n : ℝ) * (optimalConstant n - esseenConstant))
    (hc_lo : c0Lo.toReal ≤ optimalConstant n)
    (hc_hi : optimalConstant n ≤ capHi.toReal)
    (hRneg_mem : RnegI.mem rNegTrue) (hRpos_mem : RposI.mem rPosTrue)
    (hRmax_mem : RmaxI.mem (max rNegTrue rPosTrue))
    (hsupp : ∀ᵐ x ∂(P : Measure ℝ), x ∈ Icc (-rNegTrue) rPosTrue)
    (hhc_cap : HcCapSSound P n hcCapSOpt)
    (hroot : root.mem (thirdAbsoluteMoment P) (signedSecondMoment P)
      (thirdSignedMoment P) (halfAbsMean P))
    (hcur : StageCurSound N n P H curRaw curD)
    (hst : checkFiniteInitStageWithHCap N KI RnegI RposI RmaxI c0Lo capHi hcCapSOpt root curRaw curD st =
      some (nextRaw, nextD)) :
    StageCurSound N n P H nextRaw nextD := by
  unfold checkFiniteInitStageWithHCap at hst
  obtain ⟨htgt_ok, hst⟩ := guard_none_eq_some hst
  simp only [Bool.and_eq_true] at htgt_ok
  rcases htgt_ok with ⟨⟨hrT_v, hdT_v⟩, hrT_25_b⟩
  have hrT_25 := uratFiveLeTwoN_sound hrT_v hrT_25_b
  have hst := letFun_eq_elim (letFun_eq_elim hst)
  have hst : (match evalOkRawIn st.rawIn curRaw N, evalOkDIn st.dIn curD with
    | some rawInOpt, some dInOpt =>
      have rawTgtS := (DInterval.ofURat st.rawTarget).lo
      have dTgtS := (DInterval.ofURat st.dTarget).lo
      if checkFiniteInitTreeWithHCap N KI RnegI RposI RmaxI c0Lo capHi rawInOpt dInOpt hcCapSOpt
          rawTgtS dTgtS root st.tree = true then
        some (evalNextOpt curRaw st.rawTarget, evalNextOpt curD st.dTarget)
      else none
    | _, _ => none) = some (nextRaw, nextD) := hst
  rcases hokR : evalOkRawIn st.rawIn curRaw N with _ | rawInOpt
  · rw [hokR] at hst; cases hst
  rcases hokD : evalOkDIn st.dIn curD with _ | dInOpt
  · rw [hokR, hokD] at hst; cases hst
  rw [hokR, hokD] at hst
  have hst2 := letFun_eq_elim (letFun_eq_elim hst)
  clear hst
  have hrawIn_ok := evalOkRawIn_sound hcur.1 hokR
  have hdIn_ok := evalOkDIn_sound hcur.2 hokD
  obtain ⟨htr_ok, hst3⟩ := guard_pos_eq_some hst2
  have hp_eq := Option.some.inj hst3
  rcases Prod.mk.inj hp_eq with ⟨rfl, rfl⟩
  obtain ⟨hr_out, hd_out⟩ := checkFiniteInitTreeWithHCap_sound hP hNn hatt hc_ce hK_mem hK_exc
    hc_lo hc_hi hRneg_mem hRpos_mem hRmax_mem hsupp
    hrawIn_ok hdIn_ok hhc_cap
    ((DInterval.mem_ofURat hrT_v).1.trans hrT_25) st.tree hroot htr_ok
  have hr_tgt : conservationRemainder P n H (optimalConstant n) ≤ st.rawTarget.toReal :=
    hr_out.trans (DInterval.mem_ofURat hrT_v).1
  have hd_tgt : (n : ℝ) * supportGapDefect P ≤ (N : ℝ) * st.dTarget.toReal :=
    hd_out.trans (mul_le_mul_of_nonneg_left (DInterval.mem_ofURat hdT_v).1 (Nat.cast_nonneg N))
  refine ⟨?_, ?_⟩
  · cases hcR : curRaw with
    | none => exact ⟨hrT_v, hrT_25, hr_tgt⟩
    | some rC =>
      have hcurR := hcur.1; rw [hcR] at hcurR
      dsimp only [evalNextOpt]; split_ifs with hle
      · exact hcurR
      · exact ⟨hrT_v, hrT_25, hr_tgt⟩
  · cases hcD : curD with
    | none => exact ⟨hdT_v, hd_tgt⟩
    | some dC =>
      have hcurD := hcur.2; rw [hcD] at hcurD
      dsimp only [evalNextOpt]; split_ifs with hle
      · exact hcurD
      · exact ⟨hdT_v, hd_tgt⟩

private theorem checkFiniteInitStageListWithHCap_sound
    {N n : Nat} {KI RnegI RposI RmaxI : DInterval} {c0Lo capHi : SInt}
    {hcCapSOpt : Option SInt} {root : Box4}
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hNn : N ≤ n) {H : ℝ}
    (hatt : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n)
    (hc_ce : esseenConstant ≤ optimalConstant n)
    {K rNegTrue rPosTrue : ℝ}
    (hK_mem : KI.mem K)
    (hK_exc : K ≤ (n : ℝ) * (optimalConstant n - esseenConstant))
    (hc_lo : c0Lo.toReal ≤ optimalConstant n)
    (hc_hi : optimalConstant n ≤ capHi.toReal)
    (hRneg_mem : RnegI.mem rNegTrue) (hRpos_mem : RposI.mem rPosTrue)
    (hRmax_mem : RmaxI.mem (max rNegTrue rPosTrue))
    (hsupp : ∀ᵐ x ∂(P : Measure ℝ), x ∈ Icc (-rNegTrue) rPosTrue)
    (hhc_cap : HcCapSSound P n hcCapSOpt)
    (hroot : root.mem (thirdAbsoluteMoment P) (signedSecondMoment P)
      (thirdSignedMoment P) (halfAbsMean P)) :
    ∀ (stages : List FiniteInitStageSpec) {curRaw curD outRaw outD : Option URat},
      StageCurSound N n P H curRaw curD →
      checkFiniteInitStageListWithHCap N KI RnegI RposI RmaxI c0Lo capHi hcCapSOpt root curRaw curD stages =
        some (outRaw, outD) →
      StageCurSound N n P H outRaw outD
  | [], _, _, _, _, hcur, h => by
      simp only [checkFiniteInitStageListWithHCap, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩; exact hcur
  | st :: rest, curRaw, curD, outRaw, outD, hcur, h => by
      unfold checkFiniteInitStageListWithHCap at h
      cases hst : checkFiniteInitStageWithHCap N KI RnegI RposI RmaxI c0Lo capHi hcCapSOpt root curRaw curD st with
      | none => rw [hst] at h; cases h
      | some nxt =>
        rcases nxt with ⟨nextRaw, nextD⟩
        rw [hst] at h
        have hnxt := checkFiniteInitStageWithHCap_sound hP hNn hatt hc_ce hK_mem hK_exc hc_lo hc_hi
          hRneg_mem hRpos_mem hRmax_mem hsupp hhc_cap hroot hcur hst
        exact checkFiniteInitStageListWithHCap_sound hP hNn hatt hc_ce hK_mem hK_exc hc_lo hc_hi
          hRneg_mem hRpos_mem hRmax_mem hsupp hhc_cap hroot rest hnxt h

/-- **Complete real soundness of `checkFiniteInitChainWithHCap ch hcCapOpt = true`.** -/
theorem checkFiniteInitChainWithHCap_sound {ch : FiniteInitChainSpec} {hcCapOpt : Option URat}
    (hch : checkFiniteInitChainWithHCap ch hcCapOpt = true)
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hNn : ch.N ≤ n) {H : ℝ}
    (hatt : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n)
    (hc_ce : esseenConstant ≤ optimalConstant n)
    (hc_lo_K : esseenConstant + ch.K.toReal / (ch.N : ℝ) ≤ optimalConstant n)
    (hK_exc : ch.K.toReal ≤ (n : ℝ) * (optimalConstant n - esseenConstant))
    (hc_cap : optimalConstant n ≤ ch.cap.toReal)
    (hhc_cap : HcCapSound P n hcCapOpt)
    (hρ_root : thirdAbsoluteMoment P ∈ Icc ch.root.rl.toReal ch.root.ru.toReal)
    (hsupp : ∀ᵐ x ∂(P : Measure ℝ), x ∈ Icc (-ch.rNeg.toReal) ch.rPos.toReal) :
    ch.finalStage.rawTarget.valid = true ∧
    ch.finalStage.dTarget.valid = true ∧
    ch.finalStage.rawTarget.toReal ≤ (2 / 5 : ℝ) * (ch.N : ℝ) ∧
    conservationRemainder P n H (optimalConstant n) ≤ ch.finalStage.rawTarget.toReal ∧
    (n : ℝ) * supportGapDefect P ≤ (ch.N : ℝ) * ch.finalStage.dTarget.toReal ∧
    (∀ j : ℕ, j < 100 →
      (P : Measure ℝ).real (Ioi 0) ∈ Icc ((j : ℝ) / 100) (((j + 1 : ℕ) : ℝ) / 100) →
      ∃ e : PanelBoxExport,
        lookupPanelExport j ch.panelExports = some e ∧
        e.valid = true ∧
        conservationRemainder P n H (optimalConstant n) ≤ e.rawHi.toReal ∧
        (n : ℝ) * supportGapDefect P ≤ (ch.N : ℝ) * e.dHi.toReal ∧
        thirdAbsoluteMoment P ∈ Icc e.rlLo.toReal e.ruHi.toReal ∧
        fourthMoment P ≤ e.McHi.toReal ∧
        fifthAbsoluteMoment P ≤ e.etacHi.toReal ∧
        (0 < e.alLo.toReal ∨ 0 < e.blLo.toReal →
          ∃ g : BoundedSupportGap P, g.left < 0 ∧ 0 < g.right ∧
            e.alLo.toReal ≤ -g.left ∧ e.blLo.toReal ≤ g.right)) := by
  unfold checkFiniteInitChainWithHCap at hch
  rw [Bool.and_eq_true] at hch
  obtain ⟨hhdr, hbody⟩ := hch
  simp only [Bool.and_eq_true] at hhdr
  rcases hhdr with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hhc_pos_b, hN25_b⟩, hK_v⟩, hrN_p⟩, hrP_p⟩, hcap_p⟩, _⟩, _⟩, hroot_b⟩, hall_exp⟩
  have hN25 : 5 ≤ ch.N := Nat.le_of_ble_eq_true hN25_b
  have hhcS_sound : HcCapSSound P n (hcCapSOptOf hcCapOpt) :=
    hcCapSSound_of_hcCapSound hhc_pos_b hhc_cap
  have hrN_v := URat.valid_of_pos hrN_p
  have hrP_v := URat.valid_of_pos hrP_p
  have hcap_v := URat.valid_of_pos hcap_p
  let KI := DInterval.ofURat ch.K
  let RnegI := DInterval.ofURat ch.rNeg
  let RposI := DInterval.ofURat ch.rPos
  let RmaxUR := if URat.leVal ch.rPos ch.rNeg then ch.rNeg else ch.rPos
  let RmaxI := DInterval.ofURat RmaxUR
  let c0Lo := (DInterval.add (DInterval.ofURat ⟨4097, 10000⟩) (DInterval.divNat KI ch.N)).lo
  let capHi := (DInterval.ofURat ch.cap).hi
  let hcCapSOpt := hcCapSOptOf hcCapOpt
  have hK_mem : KI.mem ch.K.toReal := DInterval.mem_ofURat hK_v
  have hRneg_mem : RnegI.mem ch.rNeg.toReal := DInterval.mem_ofURat hrN_v
  have hRpos_mem : RposI.mem ch.rPos.toReal := DInterval.mem_ofURat hrP_v
  have hRmax_mem : RmaxI.mem (max ch.rNeg.toReal ch.rPos.toReal) := by
    dsimp [RmaxI, RmaxUR]; split_ifs with hle
    · rw [max_eq_left (URat.toReal_le_of_leVal hrP_v hrN_v hle)]
      exact hRneg_mem
    · have hge : ch.rNeg.toReal ≤ ch.rPos.toReal := by
        by_contra hgt
        exact hle ((urat_leVal_iff_toReal_le hrP_v hrN_v).mpr (not_le.mp hgt).le)
      rw [max_eq_right hge]
      exact hRpos_mem
  have hc0_le : c0Lo.toReal ≤ optimalConstant n := by
    have h4097 : (DInterval.ofURat ⟨4097, 10000⟩).mem (4097 / 10000 : ℝ) := by
      simpa [URat.toReal] using DInterval.mem_ofURat (q := ⟨4097, 10000⟩) (by decide)
    have hdi := (DInterval.mem_add h4097 (DInterval.mem_divNat hK_mem (by omega : 1 ≤ ch.N))).1
    linarith only [hdi, certConstCE_lower, hc_lo_K]
  have hcap_ge : optimalConstant n ≤ capHi.toReal :=
    hc_cap.trans (DInterval.mem_ofURat hcap_v).2
  obtain ⟨_, hroot_mem⟩ := checkMomentRootBox_sound hroot_b hP hρ_root
  have hbody := letFun_eq_elim (letFun_eq_elim (letFun_eq_elim (letFun_eq_elim
    (letFun_eq_elim (letFun_eq_elim (letFun_eq_elim (letFun_eq_elim hbody)))))))
  cases hlist : checkFiniteInitStageListWithHCap ch.N KI RnegI RposI RmaxI c0Lo capHi hcCapSOpt ch.root none none ch.stages with
  | none => rw [hlist] at hbody; cases hbody
  | some curPair =>
    rcases curPair with ⟨curRaw, curD⟩
    rw [hlist] at hbody
    have hcur := checkFiniteInitStageListWithHCap_sound hP hNn hatt hc_ce hK_mem hK_exc hc0_le hcap_ge
      hRneg_mem hRpos_mem hRmax_mem hsupp hhcS_sound hroot_mem ch.stages ⟨trivial, trivial⟩ hlist
    let st := ch.finalStage
    have hbody := letFun_eq_elim hbody
    obtain ⟨htgt_ok, hbody⟩ := guard_false_eq_true hbody
    simp only [Bool.and_eq_true] at htgt_ok
    rcases htgt_ok with ⟨⟨hrT_v, hdT_v⟩, hrT_25_b⟩
    have hrT_25 := uratFiveLeTwoN_sound hrT_v hrT_25_b
    have hbody := letFun_eq_elim (letFun_eq_elim hbody)
    have hbody : (match evalOkRawIn st.rawIn curRaw ch.N, evalOkDIn st.dIn curD with
      | some rawInOpt, some dInOpt =>
        checkFiniteInitExportTreeWithHCap ch.N KI RnegI RposI RmaxI c0Lo capHi rawInOpt dInOpt hcCapSOpt
          (DInterval.ofURat st.rawTarget).lo (DInterval.ofURat st.dTarget).lo
          ch.panelExports ch.root st.tree
      | _, _ => false) = true := hbody
    rcases hokR : evalOkRawIn st.rawIn curRaw ch.N with _ | rawInOpt
    · rw [hokR] at hbody; cases hbody
    rcases hokD : evalOkDIn st.dIn curD with _ | dInOpt
    · rw [hokR, hokD] at hbody; cases hbody
    rw [hokR, hokD] at hbody
    have hbody2 : checkFiniteInitExportTreeWithHCap ch.N KI RnegI RposI RmaxI c0Lo capHi rawInOpt dInOpt hcCapSOpt
        (DInterval.ofURat st.rawTarget).lo (DInterval.ofURat st.dTarget).lo
        ch.panelExports ch.root st.tree = true := hbody
    clear hbody
    have hrawIn_ok := evalOkRawIn_sound hcur.1 hokR
    have hdIn_ok := evalOkDIn_sound hcur.2 hokD
    obtain ⟨hr_out, hd_out, hpanels⟩ := checkFiniteInitExportTreeWithHCap_sound hall_exp hP hNn hatt hc_ce
      hK_mem hK_exc hc0_le hcap_ge hRneg_mem hRpos_mem hRmax_mem hsupp
      hrawIn_ok hdIn_ok hhcS_sound
      ((DInterval.mem_ofURat hrT_v).1.trans hrT_25) st.tree hroot_mem hbody2
    exact ⟨hrT_v, hdT_v, hrT_25,
      hr_out.trans (DInterval.mem_ofURat hrT_v).1,
      hd_out.trans (mul_le_mul_of_nonneg_left (DInterval.mem_ofURat hdT_v).1 (Nat.cast_nonneg ch.N)),
      hpanels⟩

/-- **Complete real soundness of `checkFiniteInitChain ch = true`.** -/
theorem checkFiniteInitChain_sound {ch : FiniteInitChainSpec}
    (hch : checkFiniteInitChain ch = true)
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hNn : ch.N ≤ n) {H : ℝ}
    (hatt : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n)
    (hc_ce : esseenConstant ≤ optimalConstant n)
    (hc_lo_K : esseenConstant + ch.K.toReal / (ch.N : ℝ) ≤ optimalConstant n)
    (hK_exc : ch.K.toReal ≤ (n : ℝ) * (optimalConstant n - esseenConstant))
    (hc_cap : optimalConstant n ≤ ch.cap.toReal)
    (hρ_root : thirdAbsoluteMoment P ∈ Icc ch.root.rl.toReal ch.root.ru.toReal)
    (hsupp : ∀ᵐ x ∂(P : Measure ℝ), x ∈ Icc (-ch.rNeg.toReal) ch.rPos.toReal) :
    ch.finalStage.rawTarget.valid = true ∧
    ch.finalStage.dTarget.valid = true ∧
    ch.finalStage.rawTarget.toReal ≤ (2 / 5 : ℝ) * (ch.N : ℝ) ∧
    conservationRemainder P n H (optimalConstant n) ≤ ch.finalStage.rawTarget.toReal ∧
    (n : ℝ) * supportGapDefect P ≤ (ch.N : ℝ) * ch.finalStage.dTarget.toReal ∧
    (∀ j : ℕ, j < 100 →
      (P : Measure ℝ).real (Ioi 0) ∈ Icc ((j : ℝ) / 100) (((j + 1 : ℕ) : ℝ) / 100) →
      ∃ e : PanelBoxExport,
        lookupPanelExport j ch.panelExports = some e ∧
        e.valid = true ∧
        conservationRemainder P n H (optimalConstant n) ≤ e.rawHi.toReal ∧
        (n : ℝ) * supportGapDefect P ≤ (ch.N : ℝ) * e.dHi.toReal ∧
        thirdAbsoluteMoment P ∈ Icc e.rlLo.toReal e.ruHi.toReal ∧
        fourthMoment P ≤ e.McHi.toReal ∧
        fifthAbsoluteMoment P ≤ e.etacHi.toReal ∧
        (0 < e.alLo.toReal ∨ 0 < e.blLo.toReal →
          ∃ g : BoundedSupportGap P, g.left < 0 ∧ 0 < g.right ∧
            e.alLo.toReal ≤ -g.left ∧ e.blLo.toReal ≤ g.right)) :=
  checkFiniteInitChainWithHCap_sound (hcCapOpt := none) hch hP hNn hatt hc_ce hc_lo_K hK_exc hc_cap trivial hρ_root hsupp

end IrreducibleInit

/-- Negative-control theorem: `checkFiniteInitChain` rejects a malformed `FiniteInitChainSpec`
whose root moment box fails full-simplex coverage (`[1, 6/5] × [-1/2, 1] × ...` omits `β ∈ [-1, -1/2)`). -/
theorem checkFiniteInitChain_rejects_corrupted :
    checkFiniteInitChain {
      N := 31, K := ⟨0, 1⟩, rNeg := ⟨4, 1⟩, rPos := ⟨4, 1⟩, cap := ⟨41, 100⟩,
      root := {
        rl := ⟨1, 1⟩, ru := ⟨6, 5⟩,
        bl := ⟨true, 1, 2⟩, bu := ⟨false, 1, 1⟩,
        gl := ⟨true, 6, 5⟩, gu := ⟨false, 6, 5⟩,
        ml := ⟨5, 12⟩, mu := ⟨1, 2⟩
      },
      stages := [],
      finalStage := {
        rawIn := none, dIn := none,
        rawTarget := ⟨1, 1⟩, dTarget := ⟨1, 1⟩,
        tree := .leafEmpty
      },
      panelExports := []
    } = false := by decide

end FiniteAcq
end BerryEsseen
