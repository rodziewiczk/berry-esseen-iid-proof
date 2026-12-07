module

public import integration.FixedIndexPass
public import integration.FixedIndexFeedback

/-! Replay the eight calls to conservation. A final live row retains
the gap and the mass interval used on the last call, together with the
new defect and threshold bounds returned by that call. -/

@[expose] public section
open BerryEsseen MeasureTheory Set
open Sharp.ConservationBudget
namespace Sharp.FixedIndex

def checkNextCell (n : ℕ) (ceiling : ℚ) (c : MomentCell) (L R : ℚ) (previous b : Bounds) (v : FeedbackInputs) : Bool :=
  let low := lowPrices n c L R
  let K := c.linearBand L R
  let offset := low.offsetAt n v.high
  checkRectangle ⟨4095/10000,ceiling⟩ c.rho (fun a r neg => b.checkNextAt n previous neg
    (cornerQuadratic neg a r (absCeiling c.beta) offset low.phaseSlope (previous.correctionAt n r)
      K (densityBand (previous.factorAt n)) v.omega c.gamma))

theorem nextCell_sound {n : ℕ} (hn : 0 < n) {ceiling : ℚ} {P : ProbabilityMeasure ℝ} {H : ℝ} (f : FirstViolation n P H)
    (bad : esseenConstant < optimalConstant n) {c : MomentCell} {L R : ℚ}
    (cell : SeedProjection c P L R) (ctx : PassContext n ceiling P H c L R)
    {previous b : Bounds} (old : previous.Contains (supportGapDefect P) H)
    {v : FeedbackInputs} (inputs : v.Contains n P) (checked : checkNextCell n ceiling c L R previous b v) :
    b.Contains (supportGapDefect P) H :=
  next_checked_bounds_at hn f bad ctx.score (by norm_num) cell.firstMoments.moments.1 ctx.rho_positive.le
    ctx.beta cell.coefficient inputs.omega cell.firstMoments.moments.2.2 (ctx.price _ inputs.tail) old checked

deriving instance DecidableEq for InnerGap

structure ProjectedRow where
  mass : RationalRange
  gap : InnerGap
  bounds : Bounds
  deriving DecidableEq

structure ProjectedRow.Contains (row : ProjectedRow) (P : ProbabilityMeasure ℝ) (H : ℝ) : Prop where
  mass : row.mass.Contains ((P:Measure ℝ).real (Ioi 0))
  left_pos : 0 < row.gap.left
  right_pos : 0 < row.gap.right
  support : ∀ᵐ (x : ℝ) ∂(P:Measure ℝ), x ≤ -(row.gap.left:ℝ) ∨ (row.gap.right:ℝ) ≤ x
  budget : row.bounds.Contains (supportGapDefect P) H

inductive ExitReason | defect | geometry | live
inductive ProjectionResult | empty | live (row : ProjectedRow)
  deriving DecidableEq

def ProjectionResult.Contains (out : ProjectionResult) (P : ProbabilityMeasure ℝ) (H : ℝ) : Prop :=
  match out with
  | .empty => False
  | .live row => row.Contains P H

def finish (n : ℕ) (c : MomentCell) (L R : ℚ) (reason : ExitReason) (b : Bounds)
    (mass : RationalRange) (gap : InnerGap) : Option ProjectionResult :=
  match reason with
  | .defect => if b.defect < c.compulsory then some .empty else none
  | .geometry => if (momentFeedback n c L R b.defect).possible then none else some .empty
  | .live => if 0 < gap.left ∧ 0 < gap.right then some (.live ⟨mass,gap,b⟩) else none

def replaySteps (n : ℕ) (ceiling : ℚ) (c : MomentCell) (L R : ℚ) (reason : ExitReason) (previous : Bounds)
    (mass : RationalRange) (gap : InnerGap) : List Bounds → Option ProjectionResult
  | [] => finish n c L R reason previous mass gap
  | b::bs =>
    let v := momentFeedback n c L R previous.defect
    if v.possible && checkNextCell n ceiling c L R previous b v then
      replaySteps n ceiling c L R reason b v.mass (c.innerGap previous.defect) bs
    else none

def ExitReason.validLength (reason : ExitReason) (tailLength : Nat) : Bool :=
  match reason with
  | .live => tailLength == 7
  | _ => decide (tailLength < 8)

def replayProjection (n : ℕ) (ceiling : ℚ) (c : MomentCell) (L R : ℚ) (reason : ExitReason) :
    List Bounds → Option ProjectionResult
  | [] => none
  | b::bs =>
    if (passGuard c L R && checkInitialCell n ceiling c L R b) && reason.validLength bs.length then
      replaySteps n ceiling c L R reason b c.massBand ⟨0,0⟩ bs
    else none

private theorem finish_sound {n : ℕ} (hn : 0 < n) {P : ProbabilityMeasure ℝ} {H : ℝ} (f : FirstViolation n P H)
    {c : MomentCell} {L R : ℚ} (cell : SeedProjection c P L R)
    (reason : ExitReason) {b : Bounds} (bound : b.Contains (supportGapDefect P) H)
    {mass : RationalRange} (hm : mass.Contains ((P:Measure ℝ).real (Ioi 0)))
    {g : InnerGap} (gap : ∀ᵐ x ∂(P:Measure ℝ), x ≤ -(g.left:ℝ) ∨ (g.right:ℝ) ≤ x)
    {out : ProjectionResult} (ok : finish n c L R reason b mass g = some out) :
    out.Contains P H := by
  cases reason
  · simp only [finish] at ok
    split at ok
    · rename_i h
      have lower := (MomentCell.seed_gap f.law cell.firstMoments.moments).1
      exact False.elim ((not_lt.mpr (lower.trans bound.1)) ((Rat.cast_lt (K:=ℝ)).mpr h))
    · contradiction
  · simp only [finish] at ok
    rw [ite_eq_left (feedback_inputs hn f.law f.compact cell bound.1).possible] at ok
    contradiction
  · simp only [finish] at ok
    split at ok
    · rename_i opened
      cases ok; exact ⟨hm,opened.1,opened.2,gap,bound⟩
    · contradiction

private theorem replaySteps_sound {n : ℕ} (hn : 0 < n) {ceiling : ℚ} {P : ProbabilityMeasure ℝ} {H : ℝ} (f : FirstViolation n P H)
    (bad : esseenConstant < optimalConstant n) {c : MomentCell} {L R : ℚ}
    (cell : SeedProjection c P L R) (ctx : PassContext n ceiling P H c L R) (reason : ExitReason)
    (steps : List Bounds) {b : Bounds} (bound : b.Contains (supportGapDefect P) H)
    {mass : RationalRange} (hm : mass.Contains ((P:Measure ℝ).real (Ioi 0)))
    {g : InnerGap} (gap : ∀ᵐ x ∂(P:Measure ℝ), x ≤ -(g.left:ℝ) ∨ (g.right:ℝ) ≤ x)
    {out : ProjectionResult} (ok : replaySteps n ceiling c L R reason b mass g steps = some out) :
    out.Contains P H := by
  induction steps generalizing b mass g with
  | nil => exact finish_sound hn f cell reason bound hm gap ok
  | cons next rest ih =>
    simp only [replaySteps] at ok
    split at ok
    · rename_i checked
      have v := feedback_inputs hn f.law f.compact cell bound.1
      have nextBound := nextCell_sound hn f bad cell ctx bound v (Bool.and_eq_true_iff.mp checked).2
      exact ih nextBound v.mass ((MomentCell.seed_gap f.law cell.firstMoments.moments).2 _ bound.1) ok
    · contradiction

theorem replayProjection_sound {n : ℕ} (hn : 2 < n) {ceiling : ℚ} {P : ProbabilityMeasure ℝ} {H : ℝ} (f : FirstViolation n P H)
    (bad : esseenConstant < optimalConstant n) {c : MomentCell} {L R : ℚ}
    (cell : SeedProjection c P L R) (upper : optimalConstant n ≤ (ceiling:ℝ))
    {reason : ExitReason} {steps : List Bounds} {out : ProjectionResult}
    (ok : replayProjection n ceiling c L R reason steps = some out) : out.Contains P H := by
  cases steps with
  | nil => contradiction
  | cons b bs =>
    simp only [replayProjection] at ok
    split at ok
    · rename_i allChecks
      have guards := (Bool.and_eq_true_iff.mp allChecks).1
      have ctx := PassContext.of_guard hn f bad cell upper (Bool.and_eq_true_iff.mp guards).1
      obtain ⟨a,r,ha,hr,dom⟩ := PassContext.first_quadratic_bound (by omega : 0 < n) f cell ctx
      have bound := b.first_at (f.conservation (by omega) bad) ctx.rho_positive.le cell.firstMoments.moments.1.1 dom
        (rectangle_at (Bool.and_eq_true_iff.mp guards).2 ha hr _)
      exact replaySteps_sound (by omega) f bad cell ctx reason bs bound cell.firstMoments.mass
        (Filter.Eventually.of_forall (fun x => by simpa using le_total x 0)) ok
    · contradiction

end Sharp.FixedIndex
