module

public import SmallMoments.Five.Box017.Stage4
meta import SmallMoments.Five.Box017.Stage4
meta import Mathlib.Tactic.Eval

@[expose] public section
namespace Sharp.SmallMoments.Five.Box017
open Compact

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

namespace Draw5

def rows0 : Staircase := cdfRows[
  ⟨-80, -42556, none⟩,
  ⟨-79, -39737, none⟩,
  ⟨-78, -36835, none⟩,
  ⟨-77, -33845, none⟩,
  ⟨-76, -30765, none⟩,
  ⟨-75, -27591, none⟩,
  ⟨-74, -24321, none⟩,
  ⟨-73, -20949, none⟩,
  ⟨-72, -17474, none⟩,
  ⟨-71, -13890, none⟩,
  ⟨-70, -10194, none⟩,
  ⟨-69, -6381, none⟩,
  ⟨-68, -2448, none⟩,
  ⟨-67, 1611, none⟩,
  ⟨-47, 3342, some ⟨-191391, -139762, 111666, 124130⟩⟩,
  ⟨-35, 62822, some ⟨-159840, -183718, 63879, 121793⟩⟩,
  ⟨-30, 129152, some ⟨-123069, -128214, 0, 51241⟩⟩,
  ⟨-25, 158665, some ⟨-161212, -14584, 24586, 0⟩⟩,
  ⟨-21, 192582, some ⟨-173702, -17536, 32253, 4400⟩⟩,
  ⟨-13, 220882, some ⟨-280154, -177308, 161965, 173777⟩⟩,
  ⟨-4, 259709, some ⟨-280660, -247683, 158492, 205397⟩⟩,
  ⟨2, 336729, some ⟨-271538, -405053, 115149, 243687⟩⟩,
  ⟨6, 411882, some ⟨-176481, -232107, 16225, 81520⟩⟩,
  ⟨10, 452650, some ⟨-133156, -55634, 16456, 0⟩⟩,
  ⟨19, 486461, some ⟨-161210, -96828, 91920, 81271⟩⟩,
  ⟨35, 528393, some ⟨-179137, -222483, 96277, 133887⟩⟩]

end Draw5

open Draw5 in
def g5 : Staircase :=
  rows0

private def code : HeightCode :=
  ⟨99, 210, eval% encode upper4 4 (99) 210⟩

private theorem heights_valid : code.Valid upper4 4 := by
  apply HeightCode.valid_of_checkRange (k:=8) (by decide +kernel)
  iterate 2 all_goals apply HeightCode.joinRange
  all_goals as_aux_lemma => decide +kernel

private theorem rows_valid : g5.pass (packedPoint code box upper4 4 c d) = true := by
  iterate 2
    all_goals
      apply join_checks
      · as_aux_lemma => decide +kernel
  all_goals as_aux_lemma => decide +kernel

theorem check5 : g5.pass (pointPass box upper4 4 8 c d) = true :=
  check_draw heights_valid (by decide) (by decide) rows_valid

end Sharp.SmallMoments.Five.Box017
