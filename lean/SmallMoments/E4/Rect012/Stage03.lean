module

public import SmallMoments.E4.Rect012.Rows02
public import SmallMoments.E4.Rect012.Rows03
public import SmallMoments.PackedRows
meta import SmallMoments.E4.Rect012.Rows02
meta import SmallMoments.PackedHeights
meta import Mathlib.Tactic.Eval

@[expose] public section
namespace Sharp.SmallMoments.Compact.Rect012

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false

private def code : HeightCode :=
  ⟨2736, 6800, eval% encode height2 2 (2736) 6800⟩

private theorem heights_valid : code.Valid height2 2 := by
  apply HeightCode.valid_of_checkRange (k:=13) (by decide +kernel)
  iterate 7 all_goals apply HeightCode.joinRange
  all_goals as_aux_lemma => decide +kernel

private theorem rows_valid : grid3.pass (packedRow code box height2 charge mesh) = true := by
  iterate 7
    all_goals
      apply join_checks
      · as_aux_lemma => decide +kernel
  all_goals as_aux_lemma => decide +kernel

theorem checked3 : grid3.pass (pointCheck box height2 2 12 charge mesh) = true :=
  packedStage heights_valid (by decide) (by decide) rows_valid

end Sharp.SmallMoments.Compact.Rect012
