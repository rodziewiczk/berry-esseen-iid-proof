module

public import SmallMoments.Five.Box032.Stage4
meta import SmallMoments.Five.Box032.Stage4
meta import Mathlib.Tactic.Eval

@[expose] public section
namespace Sharp.SmallMoments.Five.Box032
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
  ⟨-51, -15793, some ⟨-106614, 21756, 439, -28876⟩⟩,
  ⟨-50, 21723, none⟩,
  ⟨-49, 29009, none⟩,
  ⟨-48, 36538, none⟩,
  ⟨-47, 44317, none⟩,
  ⟨-40, 46303, some ⟨-136849, 15073, 2164, -27151⟩⟩,
  ⟨-34, 91717, some ⟨-148723, 9613, 2583, -26732⟩⟩,
  ⟨-29, 135738, some ⟨-154867, 3644, 2948, -26367⟩⟩,
  ⟨-26, 158698, some ⟨-159094, -3979, 4890, -24093⟩⟩,
  ⟨-24, 176794, some ⟨-159900, -6295, 4870, -23920⟩⟩,
  ⟨-22, 194788, some ⟨-159896, -10377, 5157, -23293⟩⟩,
  ⟨-20, 212430, some ⟨-159098, -13815, 5264, -22899⟩⟩,
  ⟨-19, 221096, some ⟨-158561, -14243, 5051, -23077⟩⟩,
  ⟨-18, 229787, some ⟨-157622, -14493, 4680, -23427⟩⟩,
  ⟨-17, 238507, some ⟨-156840, -14911, 4453, -23619⟩⟩,
  ⟨-16, 247190, some ⟨-155989, -15362, 4250, -23784⟩⟩,
  ⟨-15, 255938, some ⟨-154872, -15684, 3964, -24044⟩⟩,
  ⟨-14, 264640, some ⟨-153803, -16150, 3765, -24204⟩⟩,
  ⟨-13, 273453, some ⟨-152494, -16598, 3522, -24409⟩⟩,
  ⟨-12, 282222, some ⟨-151204, -17296, 3370, -24503⟩⟩,
  ⟨-11, 290933, some ⟨-149833, -18070, 3246, -24563⟩⟩,
  ⟨-10, 299574, some ⟨-148305, -18817, 3115, -24631⟩⟩,
  ⟨-9, 308150, some ⟨-146667, -19589, 2995, -24687⟩⟩,
  ⟨-8, 316616, some ⟨-144902, -20398, 2887, -24728⟩⟩,
  ⟨-7, 324963, some ⟨-143025, -21242, 2791, -24753⟩⟩,
  ⟨-6, 333214, some ⟨-140988, -22073, 2691, -24784⟩⟩,
  ⟨-5, 341342, some ⟨-138834, -22933, 2600, -24803⟩⟩,
  ⟨-4, 349331, some ⟨-136560, -23799, 2514, -24817⟩⟩,
  ⟨-3, 357174, some ⟨-134162, -24683, 2434, -24824⟩⟩,
  ⟨-1, 371977, some ⟨-129030, -27344, 2483, -24552⟩⟩,
  ⟨1, 387693, some ⟨-123629, -28782, 2487, -24429⟩⟩,
  ⟨4, 408203, some ⟨-115994, -28687, 2404, -24520⟩⟩,
  ⟨8, 433907, some ⟨-105466, -29363, 2197, -24420⟩⟩,
  ⟨13, 462687, some ⟨-91913, -32524, 1915, -23894⟩⟩,
  ⟨22, 504137, some ⟨-60094, -38063, 156, -21875⟩⟩]

end Draw5

open Draw5 in
def g5 : Staircase :=
  rows0

private def code : HeightCode :=
  ⟨86, 201, eval% encode upper4 4 (86) 201⟩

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

end Sharp.SmallMoments.Five.Box032
