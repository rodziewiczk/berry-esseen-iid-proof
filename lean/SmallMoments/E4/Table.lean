module

public import SmallMoments.CompactRows
public import SmallMoments.CompactWindow

/-! All 29 rectangles use the same three target coefficients and normal
comparison windows. Only the conditioning rows and window partitions vary. -/

@[expose] public section
open BerryEsseen MeasureTheory
namespace Sharp.SmallMoments.Compact

/-- Round (4097/10000)/√n down to twelve decimal places. -/
def rawRate (n : ℕ) : ℚ :=
  (Nat.sqrt ((4097 * 10^12)^2 / (10000^2 * n)) : ℚ) / 10^12

def targetFor (n : ℕ) : Target :=
  let r := Nat.sqrt (n * 10^24)
  ⟨n,rawRate n,(r:ℚ)/10^12,((r+1:ℕ):ℚ)/10^12,-10,5,10⟩

theorem valid10 : (targetFor 10).valid = true := by decide +kernel
theorem valid11 : (targetFor 11).valid = true := by decide +kernel
theorem valid12 : (targetFor 12).valid = true := by decide +kernel

def RawBound (P : ProbabilityMeasure ℝ) (t : ℝ) (n : ℕ) : Prop :=
  rawSumCDF P n t - gaussianCDF (t / Real.sqrt n) ≤ (rawRate n:ℝ)*thirdAbsoluteMoment P

/-- The conclusion supplied by a single table. -/
def TableBounds (b : Box) : Prop :=
  ∀ {P : ProbabilityMeasure ℝ}, StandardizedLaw P → Supported P →
    (∫ x : ℝ, x^3 ∂(P:Measure ℝ)) ∈ Set.Icc (momentUnits b.gLo) (momentUnits b.gHi) →
    thirdAbsoluteMoment P ∈ Set.Icc (momentUnits b.rLo) (momentUnits b.rHi) →
    ∀ t : ℝ, RawBound P t 10 ∧ RawBound P t 11 ∧ RawBound P t 12

end Sharp.SmallMoments.Compact
