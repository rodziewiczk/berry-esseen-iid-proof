module

public import UniformTail.ProjectionContext

/-! The numerical projection is exactly the existing eight-pass checker.
The uniform proof checks additional decay denominators at the floor and
retains a scaled defect bound for the actual sample size in each live row. -/

@[expose] public section
open Real MeasureTheory Set BerryEsseen Sharp.ConservationBudget Sharp.FixedIndex
namespace Sharp.UniformTail

def projectedAt (out : ProjectionResult) (N n : ℕ) (P : ProbabilityMeasure ℝ) (H : ℝ) : Prop :=
  match out with
  | .empty => False
  | .live row => row.Contains P H ∧ (n:ℝ)*supportGapDefect P ≤ (N:ℝ)*(row.bounds.defect:ℝ)

def stepGuards (N : ℕ) (c : MomentCell) (L R : ℚ) (previous : Bounds) : List Bounds → Bool
  | [] => true
  | b::bs => feedbackCheck N c L R previous.defect && stepGuards N c L R b bs

def projectionGuards (N : ℕ) (c : MomentCell) (L R : ℚ) : List Bounds → Bool
  | [] => false
  | b::bs => contextCheck N c L R && stepGuards N c L R b bs

private theorem finish_uniform {N n : ℕ} (hN : 0 < N) (hn : N ≤ n)
    {P : ProbabilityMeasure ℝ} {H : ℝ} (f : FirstViolation n P H)
    {c : MomentCell} {L R : ℚ} (cell : SeedProjection c P L R)
    (reason : ExitReason) {b : Bounds} (bound : (atActual b N n).Contains (supportGapDefect P) H)
    {mass : RationalRange} (hm : mass.Contains ((P:Measure ℝ).real (Ioi 0)))
    {g : InnerGap} (gap : ∀ᵐ x ∂(P:Measure ℝ), x ≤ -(g.left:ℝ) ∨ (g.right:ℝ) ≤ x)
    {out : ProjectionResult} (ok : finish N c L R reason b mass g = some out) :
    projectedAt out N n P H := by
  have raw := unscaled hN hn f.law.supportGapDefect_nonneg bound
  cases reason with
  | defect =>
    simp only [finish] at ok
    split at ok
    · rename_i flag
      have lower := (MomentCell.seed_gap f.law cell.firstMoments.moments).1
      exact False.elim ((not_lt.mpr (lower.trans raw.1)) ((Rat.cast_lt (K:=ℝ)).mpr flag))
    · contradiction
  | geometry =>
    simp only [finish] at ok
    rw [ite_eq_left (feedback_inputs hN f.law f.compact cell raw.1).possible] at ok
    contradiction
  | live =>
    simp only [finish] at ok
    split at ok
    · rename_i opened
      cases ok
      exact ⟨⟨hm,opened.1,opened.2,gap,raw⟩,((scaled_iff (hN.trans_le hn) b _ H).mp bound).1⟩
    · contradiction

private theorem replay_steps {N n : ℕ} (hN : 0 < N) (hn : N ≤ n) {cap : ℚ}
    {P : ProbabilityMeasure ℝ} {H : ℝ} (f : FirstViolation n P H) (bad : esseenConstant < optimalConstant n)
    {c : MomentCell} {L R : ℚ} (cell : SeedProjection c P L R)
    (ctx : ProjectionContext N n cap P H c L R) (reason : ExitReason) (steps : List Bounds)
    {b : Bounds} (bound : (atActual b N n).Contains (supportGapDefect P) H)
    {mass : RationalRange} (hm : mass.Contains ((P:Measure ℝ).real (Ioi 0)))
    {g : InnerGap} (gap : ∀ᵐ x ∂(P:Measure ℝ), x ≤ -(g.left:ℝ) ∨ (g.right:ℝ) ≤ x)
    {out : ProjectionResult} (guards : stepGuards N c L R b steps)
    (ok : replaySteps N cap c L R reason b mass g steps = some out) : projectedAt out N n P H := by
  induction steps generalizing b mass g with
  | nil => exact finish_uniform hN hn f cell reason bound hm gap ok
  | cons next rest ih =>
    obtain ⟨one,remaining⟩ := Bool.and_eq_true_iff.mp guards
    simp only [replaySteps] at ok
    split at ok
    · rename_i checks
      have raw := unscaled hN hn f.law.supportGapDefect_nonneg bound
      have v := feedback_inputs_at_floor hN hn f.law f.compact cell raw.1 ctx.broad one
      have updated := next_bounds hN hn f bad ctx.score (by norm_num) cell.firstMoments.moments.1
        ctx.rho.le ctx.beta cell.coefficient v.omega cell.firstMoments.moments.2.2 (ctx.fourier _ v.tail)
        bound (Bool.and_eq_true_iff.mp checks).2
      exact ih updated v.mass ((MomentCell.seed_gap f.law cell.firstMoments.moments).2 _ raw.1) remaining ok
    · contradiction

theorem projection_at_floor {N n : ℕ} (hN : 2 < N) (hn : N ≤ n) {cap : ℚ}
    {P : ProbabilityMeasure ℝ} {H : ℝ} (f : FirstViolation n P H) (bad : esseenConstant < optimalConstant n)
    {c : MomentCell} {L R : ℚ} (cell : SeedProjection c P L R) (upper : optimalConstant n ≤ (cap:ℝ))
    {reason : ExitReason} {steps : List Bounds} {out : ProjectionResult}
    (guards : projectionGuards N c L R steps) (ok : replayProjection N cap c L R reason steps = some out) :
    projectedAt out N n P H := by
  cases steps with
  | nil => contradiction
  | cons b bs =>
    obtain ⟨safe,rest⟩ := Bool.and_eq_true_iff.mp guards
    simp only [replayProjection] at ok
    split at ok
    · rename_i checked
      obtain ⟨main,_⟩ := Bool.and_eq_true_iff.mp checked
      obtain ⟨guard,first⟩ := Bool.and_eq_true_iff.mp main
      have pos : 0 < N := by omega
      have ctx := ProjectionContext.make hN hn f bad cell upper guard safe
      have bound := ctx.first pos hn f bad cell first
      exact replay_steps pos hn f bad cell ctx reason bs bound cell.firstMoments.mass
        (Filter.Eventually.of_forall (fun x => by simpa using le_total x 0)) rest ok
    · contradiction

end Sharp.UniformTail
#print axioms Sharp.UniformTail.projection_at_floor
