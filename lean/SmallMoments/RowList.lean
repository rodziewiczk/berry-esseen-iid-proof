module

public import SmallMoments.CompactRows

/-! Keep each input table in increasing threshold order. The notation
only constructs a balanced tree. Soundness of lookup needs no claim
about the ordering or even the number of points produced here. -/

public meta section
open Lean
namespace Sharp.SmallMoments

private def balanced (rows : Array Term) (lo hi : Nat) : MacroM Term := do
  if hi ≤ lo then
    return ← `(Staircase.empty)
  let mid := (lo+hi)/2
  let left ← balanced rows lo mid
  let right ← balanced rows (mid+1) hi
  let point := rows[mid]!
  `(Staircase.node $left $point $right)
termination_by hi-lo
decreasing_by all_goals omega

macro "cdfRows[" rows:term,* "]" : term =>
  balanced rows.getElems 0 rows.getElems.size

end Sharp.SmallMoments
