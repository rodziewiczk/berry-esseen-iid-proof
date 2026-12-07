module

public import SmallMoments.Five.Box030.Stage4
meta import SmallMoments.Five.Box030.Stage4
meta import Mathlib.Tactic.Eval

@[expose] public section
namespace Sharp.SmallMoments.Five.Box030
open Compact

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

namespace Draw5

def rows0 : Staircase := cdfRows[
  ⟨-80, -115843, none⟩,
  ⟨-79, -113024, none⟩,
  ⟨-78, -110122, none⟩,
  ⟨-77, -107132, none⟩,
  ⟨-76, -104052, none⟩,
  ⟨-75, -100878, none⟩,
  ⟨-74, -97608, none⟩,
  ⟨-73, -94236, none⟩,
  ⟨-72, -90761, none⟩,
  ⟨-71, -87177, none⟩,
  ⟨-70, -83481, none⟩,
  ⟨-69, -79668, none⟩,
  ⟨-68, -75735, none⟩,
  ⟨-67, -71676, none⟩,
  ⟨-66, -67487, none⟩,
  ⟨-65, -63164, none⟩,
  ⟨-64, -58700, none⟩,
  ⟨-63, -54092, none⟩,
  ⟨-62, -49333, none⟩,
  ⟨-61, -44417, none⟩,
  ⟨-60, -39340, none⟩,
  ⟨-59, -34096, none⟩,
  ⟨-58, -28677, none⟩,
  ⟨-57, -23078, none⟩,
  ⟨-56, -17292, none⟩,
  ⟨-55, -11314, none⟩,
  ⟨-54, -5135, none⟩,
  ⟨-49, -1573, some ⟨-100603, 20585, 2224, -27091⟩⟩,
  ⟨-48, 36538, none⟩,
  ⟨-47, 44317, none⟩,
  ⟨-46, 52355, none⟩,
  ⟨-45, 60657, none⟩,
  ⟨-36, 67987, some ⟨-137398, 8734, 5329, -23986⟩⟩,
  ⟨-28, 119937, some ⟨-153001, 1626, 7739, -21576⟩⟩,
  ⟨-23, 160096, some ⟨-157914, -815, 6074, -23173⟩⟩,
  ⟨-18, 206599, some ⟨-160605, -5704, 4884, -23955⟩⟩,
  ⟨-14, 237721, some ⟨-160860, -10564, 4797, -23637⟩⟩,
  ⟨-10, 272909, some ⟨-163967, -24072, 10255, -17054⟩⟩,
  ⟨-6, 311722, some ⟨-158883, -28901, 10198, -16708⟩⟩,
  ⟨-2, 344957, some ⟨-149921, -29079, 7701, -19190⟩⟩,
  ⟨2, 376882, some ⟨-142082, -30751, 7195, -19557⟩⟩,
  ⟨7, 414935, some ⟨-128956, -33474, 4920, -21502⟩⟩,
  ⟨12, 449877, some ⟨-112498, -37832, 3251, -22102⟩⟩,
  ⟨21, 499836, some ⟨-77660, -50576, 4580, -15323⟩⟩]

end Draw5

open Draw5 in
def g5 : Staircase :=
  rows0

private def code : HeightCode :=
  ⟨85, 198, eval% encode upper4 4 (85) 198⟩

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

end Sharp.SmallMoments.Five.Box030
