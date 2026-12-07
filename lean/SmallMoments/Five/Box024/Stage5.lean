module

public import SmallMoments.Five.Box024.Stage4
meta import SmallMoments.Five.Box024.Stage4
meta import Mathlib.Tactic.Eval

@[expose] public section
namespace Sharp.SmallMoments.Five.Box024
open Compact

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

namespace Draw5

def rows0 : Staircase := cdfRows[
  ⟨-80, -71871, none⟩,
  ⟨-79, -69052, none⟩,
  ⟨-78, -66150, none⟩,
  ⟨-77, -63160, none⟩,
  ⟨-76, -60080, none⟩,
  ⟨-75, -56906, none⟩,
  ⟨-74, -53636, none⟩,
  ⟨-73, -50264, none⟩,
  ⟨-72, -46789, none⟩,
  ⟨-71, -43205, none⟩,
  ⟨-70, -39509, none⟩,
  ⟨-69, -35696, none⟩,
  ⟨-68, -31763, none⟩,
  ⟨-67, -27704, none⟩,
  ⟨-66, -23515, none⟩,
  ⟨-65, -19192, none⟩,
  ⟨-64, -14728, none⟩,
  ⟨-63, -10120, none⟩,
  ⟨-51, -9923, some ⟨-97012, 15831, 6190, -22998⟩⟩,
  ⟨-39, 50939, some ⟨-134102, -5260, 15238, -9028⟩⟩,
  ⟨-32, 108794, some ⟨-137432, 2277, 3077, -23074⟩⟩,
  ⟨-27, 147715, some ⟨-145474, 5683, 3034, -26281⟩⟩,
  ⟨-23, 177270, some ⟨-157946, -4541, 10175, -18761⟩⟩,
  ⟨-20, 201948, some ⟨-166060, -13656, 16001, -12176⟩⟩,
  ⟨-17, 225976, some ⟨-169006, -18093, 19380, -8427⟩⟩,
  ⟨-15, 243262, some ⟨-173028, -23373, 24429, -2938⟩⟩,
  ⟨-13, 261395, some ⟨-173886, -26214, 25675, -1455⟩⟩,
  ⟨-11, 279096, some ⟨-174362, -29220, 26623, -257⟩⟩,
  ⟨-8, 303268, some ⟨-172155, -31763, 26318, 0⟩⟩,
  ⟨-5, 327653, some ⟨-169106, -36877, 24678, 0⟩⟩,
  ⟨-2, 353142, some ⟨-163916, -45367, 21048, 0⟩⟩,
  ⟨1, 380204, some ⟨-155704, -56821, 14991, 0⟩⟩,
  ⟨4, 407139, some ⟨-142754, -45087, 6671, -13067⟩⟩,
  ⟨7, 430641, some ⟨-136770, -37711, 5665, -20214⟩⟩,
  ⟨11, 459760, some ⟨-131786, -49706, 16376, -7045⟩⟩,
  ⟨16, 490615, some ⟨-116899, -59624, 19650, 0⟩⟩,
  ⟨24, 530896, some ⟨-84082, -61855, 15294, 0⟩⟩]

end Draw5

open Draw5 in
def g5 : Staircase :=
  rows0

private def code : HeightCode :=
  ⟨88, 203, eval% encode upper4 4 (88) 203⟩

private theorem heights_valid : code.Valid upper4 4 := by
  apply HeightCode.valid_of_checkRange (k:=8) (by decide +kernel)
  iterate 2 all_goals apply HeightCode.joinRange
  all_goals as_aux_lemma => decide +kernel

private theorem rows_valid : g5.pass (packedPoint code box upper4 4 c d) = true := by
  iterate 3
    all_goals
      apply join_checks
      · as_aux_lemma => decide +kernel
  all_goals as_aux_lemma => decide +kernel

theorem check5 : g5.pass (pointPass box upper4 4 8 c d) = true :=
  check_draw heights_valid (by decide) (by decide) rows_valid

end Sharp.SmallMoments.Five.Box024
