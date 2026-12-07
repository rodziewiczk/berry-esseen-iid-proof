module

public import UniformTail.ProjectionReplay
public import UniformTail.Predecessor
public import UniformTail.SignedRays
public import Sharp.FixedIndexSupport
import all Sharp.FixedIndexSupport

/-! Exclude a moment box by comparing the compulsory gap defect with its
upper bound from conservation. Only the predecessor smoothing estimate is
used for the score. The upper endpoint 37/20 is also the starting point of
the independent Prawitz high-moment bound. -/

@[expose] public section
open Real MeasureTheory BerryEsseen Sharp.ConservationBudget Sharp.FixedIndex
namespace Sharp.UniformTail.OuterMoment

private noncomputable def contactPrice (z : ℝ) :=
  -z^3 + (3/2)*(37/20)*z^2 + 3*z + (37/20)/32

private theorem outer_ray {z : ℝ} (hz : 13/3 ≤ z) :
    contactPrice z ≤ 0 ∧ z^3/15+z/5+1/4 + (819/2000)*contactPrice z ≤ 0 := by
  obtain ⟨v,hv,rfl⟩ := le_iff_exists_nonneg_add.mp hz
  unfold contactPrice
  constructor <;> nlinarith only [hv,sq_nonneg v,pow_nonneg hv 3]

private theorem coarse_support {n : ℕ} (hn : 15 ≤ n) {P : ProbabilityMeasure ℝ} {H : ℝ}
    (f : FirstViolation n P H) (bad : esseenConstant < optimalConstant n)
    (cap : thirdAbsoluteMoment P ≤ 37/20) : ∀ t ∈ (P : Measure ℝ).support, |t| < 13/3 := by
  intro t ht
  by_contra! hz
  obtain ⟨negative,excluded⟩ := outer_ray hz
  apply impossible_ray (scalar_contact hn f bad ht) _ negative _ excluded
  · unfold contactPrice
    nlinarith only [cap,mul_le_mul_of_nonneg_right cap (sq_nonneg |t|)]
  · linarith only [esseen_enclosure.1,bad]

def ray : SupportRay.Envelope := ⟨39,RationalRoot.upper (40/39),RationalRoot.lower 39⟩

def ceiling : ℚ := 417057/1000000

structure Witness where
  left : ℚ
  right : ℚ
  history : List Bounds

def Witness.check (w : Witness) (c : MomentCell) : Bool :=
  decide (0 ≤ c.rho.lo ∧ c.rho.hi ≤ 37/20) &&
  ray.check false c.rho.hi (-c.beta.lo) w.left &&
  ray.check true c.rho.hi c.beta.hi w.right &&
  projectionGuards 40 c w.left w.right w.history &&
  decide (replayProjection 40 ceiling c w.left w.right .defect w.history = some .empty)

theorem Witness.excludes {w : Witness} {c : MomentCell} (ok : w.check c) {n : ℕ} (hn : 40 ≤ n)
    {P : ProbabilityMeasure ℝ} {H : ℝ} (f : FirstViolation n P H)
    (previous : optimalConstant (n-1) ≤ esseenConstant) (bad : esseenConstant < optimalConstant n)
    (moments : c.Contains P) : False := by
  simp only [Witness.check,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨lower,cap⟩,neg⟩,pos⟩,guard⟩,replay⟩ := ok
  cases n with
  | zero => omega
  | succ m =>
    have bound := moments.1.2.trans ((Rat.cast_le (K:=ℝ)).mpr cap)
    push_cast at bound
    have coarse := coarse_support (by omega) f bad bound
    have radii := support_from_floor (e:=ray) (by decide +kernel) (by change 39 ≤ m; omega)
      f bad coarse moments.1 moments.2.1 neg pos
    have actual := SeedProjection.of_radii f.law moments lower radii
    have score := (smoothing_upper (N:=40) (by decide) hn (by decide +kernel) previous).trans
      ((Rat.cast_le (K:=ℝ)).mpr (by decide +kernel : smoothingUpper 40 ≤ ceiling))
    exact projection_at_floor (by decide : 2 < 40) hn f bad actual score guard replay

end Sharp.UniformTail.OuterMoment
#print axioms Sharp.UniformTail.OuterMoment.Witness.excludes
