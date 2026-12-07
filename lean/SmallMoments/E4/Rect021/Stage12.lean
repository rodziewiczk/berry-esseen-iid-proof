module

public import SmallMoments.E4.Rect021.Rows11
public import SmallMoments.E4.Rect021.Rows12
public import SmallMoments.PackedRows
meta import SmallMoments.E4.Rect021.Rows11
meta import SmallMoments.PackedHeights
meta import Mathlib.Tactic.Eval

@[expose] public section
namespace Sharp.SmallMoments.Compact.Rect021

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false

private def code : HeightCode :=
  ⟨2596, 6067, eval% encode height11 11 (2596) 6067⟩

private theorem heights_valid : code.Valid height11 11 := by
  apply HeightCode.valid_of_checkRange (k:=13) (by decide +kernel)
  iterate 7 all_goals apply HeightCode.joinRange
  all_goals as_aux_lemma => decide +kernel

private theorem rows_valid : grid12.pass (packedRow code box height11 charge mesh) = true := by
  iterate 4
    all_goals
      apply join_checks
      · as_aux_lemma => decide +kernel
  all_goals as_aux_lemma => decide +kernel

theorem checked12 : grid12.pass (pointCheck box height11 11 12 charge mesh) = true :=
  packedStage heights_valid (by decide) (by decide) rows_valid

end Sharp.SmallMoments.Compact.Rect021
