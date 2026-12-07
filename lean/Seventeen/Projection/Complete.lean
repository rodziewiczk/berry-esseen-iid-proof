module
public import Seventeen.Step
public import Seventeen.Projection.Band00
public import Seventeen.Projection.Band01
public import Seventeen.Projection.Band02
public import Seventeen.Projection.Band03
public import Seventeen.Projection.Band04
public import Seventeen.Projection.Band05
public import Seventeen.Projection.Band06
public import Seventeen.Projection.Band07
public import Seventeen.Projection.Band08
public import Seventeen.Projection.Band09
public import Seventeen.Projection.Band10
@[expose] public section
namespace Sharp.Seventeen.Projection
open BerryEsseen MeasureTheory Sharp.FixedIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 0
noncomputable def table : Catalog := fun k => match k with
  | ⟨0, _⟩ => .replay certifiedBand00
  | ⟨1, _⟩ => .replay certifiedBand01
  | ⟨2, _⟩ => .replay certifiedBand02
  | ⟨3, _⟩ => .replay certifiedBand03
  | ⟨4, _⟩ => .replay certifiedBand04
  | ⟨5, _⟩ => .replay certifiedBand05
  | ⟨6, _⟩ => .replay certifiedBand06
  | ⟨7, _⟩ => .replay certifiedBand07
  | ⟨8, _⟩ => .replay certifiedBand08
  | ⟨9, _⟩ => .replay certifiedBand09
  | ⟨10, _⟩ => .replay certifiedBand10
  | ⟨11, _⟩ => .high (show (169/125:ℚ) ≤ Seed.band11.val.rho.lo by decide +kernel)
  | ⟨12, _⟩ => .high (show (169/125:ℚ) ≤ Seed.band12.val.rho.lo by decide +kernel)
  | ⟨13, _⟩ => .high (show (169/125:ℚ) ≤ Seed.band13.val.rho.lo by decide +kernel)
  | ⟨14, _⟩ => .high (show (169/125:ℚ) ≤ Seed.band14.val.rho.lo by decide +kernel)
  | ⟨15, _⟩ => .high (show (169/125:ℚ) ≤ Seed.band15.val.rho.lo by decide +kernel)
  | ⟨16, _⟩ => .high (show (169/125:ℚ) ≤ Seed.band16.val.rho.lo by decide +kernel)
  | ⟨17, _⟩ => .high (show (169/125:ℚ) ≤ Seed.band17.val.rho.lo by decide +kernel)
  | ⟨18, _⟩ => .high (show (169/125:ℚ) ≤ Seed.band18.val.rho.lo by decide +kernel)
  | ⟨19, _⟩ => .high (show (169/125:ℚ) ≤ Seed.band19.val.rho.lo by decide +kernel)
  | ⟨20, _⟩ => .high (show (169/125:ℚ) ≤ Seed.band20.val.rho.lo by decide +kernel)
  | ⟨21, _⟩ => .high (show (169/125:ℚ) ≤ Seed.band21.val.rho.lo by decide +kernel)
  | ⟨22, _⟩ => .high (show (169/125:ℚ) ≤ Seed.band22.val.rho.lo by decide +kernel)
  | ⟨23, _⟩ => .high (show (169/125:ℚ) ≤ Seed.band23.val.rho.lo by decide +kernel)
  | ⟨k+24, impossible⟩ => by change k+24 < 24 at impossible; omega

theorem first_violator_in_strip (pred : optimalConstant 16 ≤ esseenConstant)
    (bad : esseenConstant < optimalConstant 17) :
    ∃ (P : ProbabilityMeasure ℝ) (H : ℝ), FirstViolation 17 P H ∧
      ∃ (i : Fin 840) (a : ProjectedCell), a ∈ table.rows.filter (fun r => r.meets (probabilityStrip i)) ∧
        a.Contains P H ∧ (probabilityStrip i).Contains ((P : Measure ℝ).real (Set.Ioi 0)) ∧
        totalCondVariance P ≤ (a.varianceCap (probabilityStrip i) : ℝ) :=
  table.placement grid pred bad

end Sharp.Seventeen.Projection
#print axioms Sharp.Seventeen.Projection.first_violator_in_strip
