module

public import SmallMoments.E4.Rect011.Rows07
public import SmallMoments.E4.Rect011.Rows08
public import SmallMoments.PackedRows
meta import SmallMoments.E4.Rect011.Rows07
meta import SmallMoments.PackedHeights
meta import Mathlib.Tactic.Eval

@[expose] public section
namespace Sharp.SmallMoments.Compact.Rect011

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false

private def code : HeightCode :=
  ⟨3456, 7679, eval% encode height7 7 (3456) 7679⟩

private theorem heights_valid : code.Valid height7 7 := by
  apply HeightCode.valid_of_checkRange (k:=13) (by decide +kernel)
  iterate 7 all_goals apply HeightCode.joinRange
  all_goals as_aux_lemma => decide +kernel

private theorem rows_valid : grid8.pass (packedRow code box height7 charge mesh) = true := by
  iterate 9
    all_goals
      apply join_checks
      · as_aux_lemma => decide +kernel
  all_goals as_aux_lemma => decide +kernel

theorem checked8 : grid8.pass (pointCheck box height7 7 12 charge mesh) = true :=
  packedStage heights_valid (by decide) (by decide) rows_valid

end Sharp.SmallMoments.Compact.Rect011
