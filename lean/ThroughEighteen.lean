module

public import ThroughSeventeen
public import Eighteen.Complete

/-! The bound at fourteen is the sole premise of the four induction steps. -/

@[expose] public section
open BerryEsseen
namespace Sharp

theorem fourteen_to_eighteen (h14 : optimalConstant 14 ≤ esseenConstant) :
    optimalConstant 18 ≤ esseenConstant :=
  Eighteen.seventeen_to_eighteen (fourteen_to_seventeen h14)

open Lean in
run_cmd
  for name in (← collectAxioms ``fourteen_to_eighteen) do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains name do
      throwError "unexpected axiom in the composed proof: {name}"

end Sharp

#print axioms Sharp.fourteen_to_eighteen
