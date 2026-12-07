module

public import integration.PeriodArcTable
public import integration.StripReplay

/-! A refinement uses the same Fourier bound at all eight corners.
Check that bound once, then use its exact rational value at each corner.
The output is the original refinement predicate. -/

@[expose] public section
open Sharp.Fifteen Sharp.ConservationBudget Sharp.HighFrequency
namespace Sharp.ClusterSide

structure CornerInputs where
  moments : MomentCell
  offset : ℚ
  slope : ℚ
  linear : RationalRange
  omega : RationalRange
  deriving DecidableEq

variable {idx : StripIndex}

def CornerInputs.check (c : CornerInputs) (old new : Bounds) (i : StripIndex := index15) : Bool :=
  let m := c.moments
  checkRectangle ⟨4095/10000,i.ceiling m.rho.lo⟩ m.rho (fun C r neg => new.checkNextAt i.n old neg
    (cornerQuadratic neg C r (FixedIndex.absCeiling m.beta) c.offset c.slope
      (old.correctionAt i.n r) c.linear (densityBand (old.factorAt i.n)) c.omega m.gamma))

def ArcTable.cornerInputs {n : ℕ} (table : ArcTable n) (s : StripData) (a : Geometry) (b : StripMomentBounds) : CornerInputs :=
  let v := s.p.bernoulliVariance.lo
  let high := table.price (2*v) (1/v) (s.next a).width b.fourth
  let low := s.lowPrices n b
  ⟨b.moments,low.offsetAt n high,low.phaseSlope,b.linear,s.omegaBand a b⟩

theorem checkedCorners {table : ArcTable idx.n} (arcs : table.check) {s : StripData} {a : Geometry}
    {b : StripMomentBounds} (same : up b.fourth 16 = table.fourth) {c : CornerInputs}
    (inputs : ArcTable.cornerInputs table s a b = c) {old new : Bounds} (checked : c.check old new idx) :
    s.checkConservation a b old new idx := by
  subst c
  unfold StripData.checkConservation StripData.highPrice
  dsimp only
  rw [table.exact arcs _ _ _ _ same]
  exact checked

theorem RefinementPass.check_of_shared {pass : RefinementPass} {t : StripProblem idx} {v : RefinementState}
    {table : ArcTable idx.n} (arcs : table.check)
    (rounded : up (t.enclosed v pass).fourth 16 = table.fourth) {corners : CornerInputs}
    (inputs : ArcTable.cornerInputs table (t.data v pass.radii) pass.steps.penultimate (t.enclosed v pass) = corners)
    (physical : t.checkRadii v pass.radii && pass.steps.check (t.data v pass.radii) (t.firstGeometry v pass.radii) &&
      (t.data v pass.radii).fourierGuard pass.steps.penultimate (t.enclosed v pass))
    (checked : corners.check v.bounds pass.budget idx) : pass.check t v :=
  Bool.and_eq_true_iff.mpr ⟨physical,checkedCorners (idx:=idx) arcs rounded inputs checked⟩

/-- Once a geometric update fixes its input, all remaining copies of that
same input have the same guard and output. -/
private theorem fixedTrace {s : StripData} {z : Geometry} (guard : s.roundGuard z) (fixed : s.next z = z)
    {tail : List Geometry} {last : Geometry} (same : tail.all (fun a => decide (a = z))) (ends : z = last) :
    s.trace z tail last := by
  induction tail with
  | nil => exact decide_eq_true ends
  | cons a rest ih =>
    obtain ⟨equal,restOk⟩ := Bool.and_eq_true_iff.mp same
    have sameHead : a = z := of_decide_eq_true equal
    subst a
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨guard,decide_eq_true fixed⟩,ih restOk⟩

def StripData.traceUntilFixed (s : StripData) (z : Geometry) : List Geometry → Geometry → Bool
  | [], last => decide (z = last)
  | a :: rest, last => s.roundGuard z && decide (s.next z = a) &&
      (if z = a then rest.all (fun v => decide (v = a)) && decide (a = last)
       else s.traceUntilFixed a rest last)

theorem StripData.trace_of_untilFixed {s : StripData} {z : Geometry} {tail : List Geometry} {last : Geometry}
    (checked : s.traceUntilFixed z tail last) : s.trace z tail last := by
  induction tail generalizing z with
  | nil => exact checked
  | cons a rest ih =>
    obtain ⟨⟨guard,move⟩,next⟩ := (Bool.and_eq_true_iff.mp checked).imp_left Bool.and_eq_true_iff.mp
    refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨guard,move⟩,?_⟩
    by_cases stationary : z = a
    · rw [ite_eq_left stationary] at next
      subst z
      simp only [Bool.and_eq_true,decide_eq_true_eq] at next
      exact fixedTrace guard (of_decide_eq_true move) next.1 next.2
    · exact ih (by simpa only [ite_eq_right stationary] using next)

def NineSteps.checkUntilFixed (w : NineSteps) (s : StripData) (z : Geometry) : Bool :=
  let a := w.penultimate
  decide (w.intermediate.length = 8) && s.traceUntilFixed z w.intermediate a &&
    s.roundGuard a && decide ((s.next a).theta < 1 ∧ 0 < s.jointPrice a)

theorem NineSteps.check_of_untilFixed {w : NineSteps} {s : StripData} {z : Geometry}
    (checked : w.checkUntilFixed s z) : w.check s z := by
  simp only [checkUntilFixed,Bool.and_eq_true] at checked
  simp only [check,Bool.and_eq_true]
  exact ⟨⟨⟨checked.1.1.1,StripData.trace_of_untilFixed checked.1.1.2⟩,checked.1.2⟩,checked.2⟩

theorem RefinementPass.check_certificate {pass : RefinementPass} {t : StripProblem idx} {v : RefinementState}
    {table : ArcTable idx.n} (arcs : table.check)
    (rounded : up (t.enclosed v pass).fourth 16 = table.fourth) {corners : CornerInputs}
    (inputs : ArcTable.cornerInputs table (t.data v pass.radii) pass.steps.penultimate (t.enclosed v pass) = corners)
    (physical : t.checkRadii v pass.radii && pass.steps.checkUntilFixed (t.data v pass.radii) (t.firstGeometry v pass.radii) &&
      (t.data v pass.radii).fourierGuard pass.steps.penultimate (t.enclosed v pass))
    (checked : corners.check v.bounds pass.budget idx) : pass.check t v := by
  simp only [Bool.and_eq_true] at physical
  exact check_of_shared arcs rounded inputs (Bool.and_eq_true_iff.mpr
    ⟨Bool.and_eq_true_iff.mpr ⟨physical.1.1,NineSteps.check_of_untilFixed physical.1.2⟩,physical.2⟩) checked

end Sharp.ClusterSide
