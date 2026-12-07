module

import all SharpResult
import all SharpAll
import all SharpChain
import all BaseThroughFourteen
import all SmallMoments.E4.Steps
import all SmallMoments.E4.Assembly
import all SmallMoments.E4.AllTables
import all SmallMoments.E4.Coverage
import all SmallMoments.E4.LowTen
import all SmallMoments.E4.LowEleven
import all SmallMoments.E4.LowTwelve
import all SmallMoments.E4.Rect001.Bounds
import all SmallMoments.E4.Rect002.Bounds
import all SmallMoments.E4.Rect003.Bounds
import all SmallMoments.E4.Rect004.Bounds
import all SmallMoments.E4.Rect005.Bounds
import all SmallMoments.E4.Rect006.Bounds
import all SmallMoments.E4.Rect007.Bounds
import all SmallMoments.E4.Rect008.Bounds
import all SmallMoments.E4.Rect009.Bounds
import all SmallMoments.E4.Rect010.Bounds
import all SmallMoments.E4.Rect011.Bounds
import all SmallMoments.E4.Rect012.Bounds
import all SmallMoments.E4.Rect013.Bounds
import all SmallMoments.E4.Rect014.Bounds
import all SmallMoments.E4.Rect015.Bounds
import all SmallMoments.E4.Rect016.Bounds
import all SmallMoments.E4.Rect017.Bounds
import all SmallMoments.E4.Rect018.Bounds
import all SmallMoments.E4.Rect019.Bounds
import all SmallMoments.E4.Rect020.Bounds
import all SmallMoments.E4.Rect021.Bounds
import all SmallMoments.E4.Rect022.Bounds
import all SmallMoments.E4.Rect023.Bounds
import all SmallMoments.E4.Rect024.Bounds
import all SmallMoments.E4.Rect025.Bounds
import all SmallMoments.E4.Rect026.Bounds
import all SmallMoments.E4.Rect027.Bounds
import all SmallMoments.E4.Rect028.Bounds
import all SmallMoments.E4.Rect029.Bounds
meta import Lean.Util.CollectAxioms

/-! The proof target is SharpResult. This separate command checks its
axioms and follows the new steps through the bodies of the theorems. -/

open Lean Sharp Sharp.SmallMoments.Compact

private meta def checkAxioms (name : Name) : Elab.Command.CommandElabM Unit := do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let used ← collectAxioms name
  for a in used do
    unless allowed.contains a do
      throwError "Unexpected axiom in {name}: {a}"
  logInfo m!"{name}: {used}"

/-- Require references in the proof term itself. Importing a module is insufficient. -/
private meta def checkReferences (claim : Name) (required : List Name) :
    Elab.Command.CommandElabM Unit := do
  let env ← getEnv
  let some (.thmInfo decl) := env.checked.get.find? claim
    | throwError "Missing theorem body for {claim}"
  let used := decl.value.getUsedConstants
  for premise in required do
    unless used.contains premise do
      throwError "Missing proof reference from {claim} to {premise}"

run_cmd do
  for name in [``SmallMoments.two_constant, ``SmallMoments.three_constant,
      ``SmallMoments.four_constant, ``SmallMoments.Five.five_constant,
      ``BerryEsseen.starting_cases_n1_to_9, ``Catalog.covers_law,
      ``first_violation_moment_ceiling, ``below_count_cutoff, ``certified_tables,
      ``nine_to_ten, ``ten_to_eleven, ``eleven_to_twelve, ``base_one_through_fourteen,
      ``Step15.fourteen_to_fifteen, ``Step16.fifteen_to_sixteen,
      ``Seventeen.sixteen_to_seventeen, ``Eighteen.seventeen_to_eighteen,
      ``UniformTail.step_from_nineteen, ``sharp_upper_all_indices, ``upper_bound,
      ``constant_optimal, ``optimal_constants_converge, ``fixed_bernoulli_converges,
      ``BerryEsseen.fullManuscriptStatement] do
    checkAxioms name

run_cmd do
  for result in [``constant_optimal, ``optimal_constants_converge, ``fixed_bernoulli_converges] do
    checkReferences result [``upper_bound]
  checkReferences ``BerryEsseen.fullManuscriptStatement
    [``upper_bound, ``constant_optimal, ``optimal_constants_converge]
  checkReferences ``upper_bound [``sharp_upper_all_indices]
  checkReferences ``sharp_upper_all_indices
    [``upper_from_uniform_step, ``UniformTail.step_from_nineteen]
  checkReferences ``upper_from_uniform_step
    [``base_one_through_fourteen, ``Step15.fourteen_to_fifteen, ``Step16.fifteen_to_sixteen,
     ``Seventeen.sixteen_to_seventeen, ``Eighteen.seventeen_to_eighteen]
  checkReferences ``base_one_through_fourteen
    [``BerryEsseen.starting_cases_n1_to_9, ``nine_to_ten, ``ten_to_eleven, ``eleven_to_twelve,
     ``BerryEsseen.optimalConstant_13_le_of_pred, ``BerryEsseen.optimalConstant_14_le_of_pred]
  for (step, low) in [(``nine_to_ten, ``BerryEsseen.low_moment_10_excluded),
      (``ten_to_eleven, ``BerryEsseen.low_moment_11_excluded),
      (``eleven_to_twelve, ``BerryEsseen.low_moment_12_excluded)] do
    checkReferences step [``step_of_tables, ``certified_tables, low]
    checkReferences low [``below_count_cutoff]
  checkReferences ``step_of_tables
    [``FixedIndex.exists_first_violation, ``first_violation_moment_ceiling, ``Catalog.covers_law]
  checkReferences ``Catalog.covers_law [``Catalog.checked]
  logInfo "Verified proof references from all four results to the E.4 step and its coverage."

run_cmd do
  let mut claims := []
  for i in [1:30] do
    let suffix := if i < 10 then s!"00{i}" else s!"0{i}"
    let rect := Name.str `Sharp.SmallMoments.Compact ("Rect" ++ suffix)
    let claim := Name.str rect "cdf_bounds"
    claims := claim :: claims
    checkAxioms claim
    let stages := (List.range 12).map fun j => Name.str rect s!"checked{j+1}"
    let windows := [10,11,12].map fun j => Name.str rect s!"terminal{j}"
    checkReferences claim (stages ++ windows)
  checkReferences ``certified_tables claims
  logInfo "Verified all 29 rectangles, 348 conditioning stages and 87 terminal bounds."

#check BerryEsseen.fullManuscriptStatement
#check nine_to_ten
#check ten_to_eleven
#check eleven_to_twelve
#check UniformTail.step_from_nineteen
#check sharp_upper_all_indices
#check upper_bound
#check constant_optimal
#check optimal_constants_converge
#check fixed_bernoulli_converges

open MeasureTheory ProbabilityTheory Filter Topology BerryEsseen

/-- Check the sign, normalization, quantifiers and side conditions of the upper bound
against the iid product measure and the standard normal law. -/
example (n : ℕ) (hn : 0 < n) (P : ProbabilityMeasure ℝ)
    (moment : Integrable (fun t : ℝ => |t| ^ 3) (P : Measure ℝ))
    (mean : (∫ t : ℝ, t ∂(P : Measure ℝ)) = 0)
    (variance : (∫ t : ℝ, t ^ 2 ∂(P : Measure ℝ)) = 1) (x : ℝ) :
    let μ := (Measure.pi (fun _ : Fin n => (P : Measure ℝ))).map
      (fun sample : Fin n → ℝ => (∑ i, sample i) / Real.sqrt (n : ℝ))
    |μ.real (Set.Iic x) - (gaussianReal 0 1).real (Set.Iic x)| ≤
      ((3 + Real.sqrt 10) / (6 * Real.sqrt (2 * Real.pi))) *
        (∫ t : ℝ, |t| ^ 3 ∂(P : Measure ℝ)) / Real.sqrt (n : ℝ) :=
  Sharp.upper_bound n hn P ⟨moment, mean, variance⟩ x

example : IsLUB {c : ℝ | ∃ n : ℕ, 0 < n ∧ c = optimalConstant n} esseenConstant :=
  Sharp.constant_optimal

example : Tendsto optimalConstant atTop (nhds esseenConstant) :=
  Sharp.optimal_constants_converge

example : StandardizedLaw Pstar ∧
    Tendsto (fun n : ℕ => Real.sqrt n * kolmogorovDistance Pstar n / thirdAbsoluteMoment Pstar)
      atTop (nhds esseenConstant) :=
  ⟨Pstar_standardized, Sharp.fixed_bernoulli_converges⟩
