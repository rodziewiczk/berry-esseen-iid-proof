module

public import SmallMoments.Five.Box008.Stage4
meta import SmallMoments.Five.Box008.Stage4
meta import Mathlib.Tactic.Eval

@[expose] public section
namespace Sharp.SmallMoments.Five.Box008
open Compact

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

namespace Draw5

def rows0 : Staircase := cdfRows[
  ⟨-238, -51508, some ⟨-15641, -267981, -48745, 158221⟩⟩,
  ⟨-189, 36331, some ⟨291553, -1032058, -446382, 849197⟩⟩,
  ⟨-173, 133684, some ⟨204029, -604541, -433490, 611469⟩⟩,
  ⟨-98, 151573, some ⟨-129591, -310881, -7186, 163011⟩⟩,
  ⟨-30, 241089, some ⟨185881, -1299906, -340503, 912558⟩⟩,
  ⟨-5, 342333, some ⟨683162, -2345156, -875432, 1789694⟩⟩,
  ⟨4, 389697, some ⟨568333, -1654720, -748419, 1305034⟩⟩,
  ⟨9, 406256, some ⟨121030, -499389, -256497, 370832⟩⟩,
  ⟨13, 414458, some ⟨-105303, -53146, -16889, 0⟩⟩,
  ⟨19, 420938, some ⟨-116666, -67452, 0, 0⟩⟩,
  ⟨100, 430656, some ⟨-89103, -363170, -31998, 204163⟩⟩,
  ⟨166, 553118, some ⟨377370, -1551385, -476885, 1095863⟩⟩,
  ⟨244, 618792, some ⟨-48396, -105069, 0, 34316⟩⟩]

end Draw5

open Draw5 in
def g5 : Staircase :=
  rows0

private def code : HeightCode :=
  ⟨596, 1186, eval% encode upper4 4 (596) 1186⟩

private theorem heights_valid : code.Valid upper4 4 := by
  apply HeightCode.valid_of_checkRange (k:=11) (by decide +kernel)
  iterate 5 all_goals apply HeightCode.joinRange
  all_goals as_aux_lemma => decide +kernel

private theorem rows_valid : g5.pass (packedPoint code box upper4 4 c d) = true := by
  iterate 1
    all_goals
      apply join_checks
      · as_aux_lemma => decide +kernel
  all_goals as_aux_lemma => decide +kernel

theorem check5 : g5.pass (pointPass box upper4 4 10 c d) = true :=
  check_draw heights_valid (by decide) (by decide) rows_valid

end Sharp.SmallMoments.Five.Box008
