module

public import Step15.Complete
public import Step16.Complete
public import Seventeen.Complete

/-! The intermediate bounds are conclusions of the preceding steps.
The only premise is the sharp bound for fourteen summands. -/

@[expose] public section
open BerryEsseen
namespace Sharp

theorem fourteen_to_seventeen (h14 : optimalConstant 14 ≤ esseenConstant) :
    optimalConstant 17 ≤ esseenConstant := by
  have h15 := Step15.fourteen_to_fifteen h14
  have h16 := Step16.fifteen_to_sixteen h15
  exact Seventeen.sixteen_to_seventeen h16

open Lean in
run_cmd
  for name in (← collectAxioms ``fourteen_to_seventeen) do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains name do
      throwError "unexpected axiom in the composed proof: {name}"

end Sharp

#print axioms Sharp.fourteen_to_seventeen
