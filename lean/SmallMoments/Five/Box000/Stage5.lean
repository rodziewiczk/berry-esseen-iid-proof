module

public import SmallMoments.Five.Box000.Stage4
meta import SmallMoments.Five.Box000.Stage4
meta import Mathlib.Tactic.Eval

@[expose] public section
namespace Sharp.SmallMoments.Five.Box000
open Compact

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

namespace Draw5

def rows0 : Staircase := cdfRows[
  ⟨-121, -44989, some ⟨-166570, -445349, 118062, 303372⟩⟩,
  ⟨-99, 69342, some ⟨-59552, -1034221, 0, 693178⟩⟩,
  ⟨-46, 105403, some ⟨-279350, -418637, 159756, 300218⟩⟩,
  ⟨-25, 192597, some ⟨-386695, -1522178, 255863, 1017297⟩⟩,
  ⟨-18, 285321, some ⟨-259747, -2070152, 110136, 1303925⟩⟩,
  ⟨-15, 334773, some ⟨-109476, -840102, 0, 540328⟩⟩,
  ⟨-10, 346607, some ⟨-226302, -126858, 92574, 88139⟩⟩,
  ⟨33, 363276, some ⟨-297542, -396721, 168865, 286978⟩⟩,
  ⟨58, 459518, some ⟨-489857, -1791926, 343681, 1180886⟩⟩,
  ⟨107, 574428, some ⟨-114581, -131439, 63006, 78496⟩⟩]

end Draw5

open Draw5 in
def g5 : Staircase :=
  rows0

private def code : HeightCode :=
  ⟨267, 548, eval% encode upper4 4 (267) 548⟩

private theorem heights_valid : code.Valid upper4 4 := by
  apply HeightCode.valid_of_checkRange (k:=10) (by decide +kernel)
  iterate 4 all_goals apply HeightCode.joinRange
  all_goals as_aux_lemma => decide +kernel

private theorem rows_valid : g5.pass (packedPoint code box upper4 4 c d) = true := by
  iterate 1
    all_goals
      apply join_checks
      · as_aux_lemma => decide +kernel
  all_goals as_aux_lemma => decide +kernel

theorem check5 : g5.pass (pointPass box upper4 4 9 c d) = true :=
  check_draw heights_valid (by decide) (by decide) rows_valid

end Sharp.SmallMoments.Five.Box000
