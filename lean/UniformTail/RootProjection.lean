module

public import UniformTail.ProjectionReplay
public import UniformTail.SignedRays
public import Sharp.FixedIndexSupport

/-! A root of the uniform moment grid is either empty or leads to a projected
row. The same proof reconstructs the signed support and replays the moment
bounds for both outcomes. The score ceiling is an explicit analytic input. -/

@[expose] public section
open Real MeasureTheory BerryEsseen Sharp.ConservationBudget Sharp.FixedIndex
namespace Sharp.UniformTail

def projectionRay : SupportRay.Envelope :=
  ⟨18, RationalRoot.upper (19/18), RationalRoot.lower 18⟩

structure RootProjection where
  left : ℚ
  right : ℚ
  reason : ExitReason
  history : List Bounds
  result : ProjectionResult

def RootProjection.check (w : RootProjection) (c : MomentCell) (ceiling : ℚ) : Bool :=
  decide (0 ≤ c.rho.lo ∧ c.rho.hi ≤ 7361/4000) &&
  projectionRay.check false c.rho.hi (-c.beta.lo) w.left &&
  projectionRay.check true c.rho.hi c.beta.hi w.right &&
  projectionGuards 19 c w.left w.right w.history &&
  decide (replayProjection 19 ceiling c w.left w.right w.reason w.history = some w.result)

theorem RootProjection.physical {w : RootProjection} {c : MomentCell} {ceiling : ℚ}
    (checked : w.check c ceiling) {n : ℕ} (hn : 19 ≤ n)
    {P : ProbabilityMeasure ℝ} {H : ℝ} (f : FirstViolation n P H)
    (bad : esseenConstant < optimalConstant n) (moments : c.Contains P)
    (upper : optimalConstant n ≤ (ceiling:ℝ)) :
    SeedProjection c P w.left w.right ∧ projectedAt w.result 19 n P H := by
  simp only [RootProjection.check, Bool.and_eq_true, decide_eq_true_eq] at checked
  obtain ⟨⟨⟨⟨⟨lower, cap⟩, negative⟩, positive⟩, guards⟩, replay⟩ := checked
  cases n with
  | zero => omega
  | succ m =>
    have momentCap := moments.1.2.trans ((Rat.cast_le (K:=ℝ)).mpr cap)
    push_cast at momentCap
    have coarse := f.support_radius (by omega) bad momentCap
    have radii := support_from_floor (e:=projectionRay) (by decide +kernel)
      (by change 18 ≤ m; omega) f bad coarse moments.1 moments.2.1 negative positive
    have seed := SeedProjection.of_radii f.law moments lower radii
    exact ⟨seed,projection_at_floor (by decide : 2 < 19) hn f bad seed upper guards replay⟩

theorem RootProjection.sound {w : RootProjection} {c : MomentCell} {ceiling : ℚ}
    (checked : w.check c ceiling) {n : ℕ} (hn : 19 ≤ n)
    {P : ProbabilityMeasure ℝ} {H : ℝ} (f : FirstViolation n P H)
    (bad : esseenConstant < optimalConstant n) (moments : c.Contains P)
    (upper : optimalConstant n ≤ (ceiling:ℝ)) :
    projectedAt w.result 19 n P H :=
  (w.physical checked hn f bad moments upper).2

end Sharp.UniformTail
#print axioms Sharp.UniformTail.RootProjection.sound
