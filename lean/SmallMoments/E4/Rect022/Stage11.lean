module

public import SmallMoments.E4.Rect022.Rows10
public import SmallMoments.E4.Rect022.Rows11
public import SmallMoments.PackedRows
meta import SmallMoments.E4.Rect022.Rows10
meta import SmallMoments.PackedHeights
meta import Mathlib.Tactic.Eval

@[expose] public section
namespace Sharp.SmallMoments.Compact.Rect022

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false

private def code : HeightCode :=
  ⟨5184, 11520, eval% encode height10 10 (5184) 11520⟩

private theorem heights_valid : code.Valid height10 10 := by
  apply HeightCode.valid_of_checkRange (k:=14) (by decide +kernel)
  iterate 8 all_goals apply HeightCode.joinRange
  all_goals as_aux_lemma => decide +kernel

private theorem rows_valid : grid11.pass (packedRow code box height10 charge mesh) = true := by
  iterate 9
    all_goals
      apply join_checks
      · as_aux_lemma => decide +kernel
  all_goals as_aux_lemma => decide +kernel

theorem checked11 : grid11.pass (pointCheck box height10 10 12 charge mesh) = true :=
  packedStage heights_valid (by decide) (by decide) rows_valid

end Sharp.SmallMoments.Compact.Rect022
