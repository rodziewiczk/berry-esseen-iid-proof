module

public import SmallMoments.Five.Box026.Stage4
meta import SmallMoments.Five.Box026.Stage4
meta import Mathlib.Tactic.Eval

@[expose] public section
namespace Sharp.SmallMoments.Five.Box026
open Compact

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

namespace Draw5

def rows0 : Staircase := cdfRows[
  ⟨-200, -71871, none⟩,
  ⟨-199, -70754, none⟩,
  ⟨-198, -69623, none⟩,
  ⟨-197, -68479, none⟩,
  ⟨-196, -67321, none⟩,
  ⟨-195, -66150, none⟩,
  ⟨-194, -64964, none⟩,
  ⟨-193, -63765, none⟩,
  ⟨-192, -62551, none⟩,
  ⟨-191, -61323, none⟩,
  ⟨-190, -60080, none⟩,
  ⟨-189, -58822, none⟩,
  ⟨-188, -57549, none⟩,
  ⟨-187, -56260, none⟩,
  ⟨-186, -54956, none⟩,
  ⟨-185, -53636, none⟩,
  ⟨-184, -52299, none⟩,
  ⟨-183, -50947, none⟩,
  ⟨-182, -49578, none⟩,
  ⟨-181, -48192, none⟩,
  ⟨-180, -46789, none⟩,
  ⟨-179, -45368, none⟩,
  ⟨-178, -43930, none⟩,
  ⟨-177, -42475, none⟩,
  ⟨-176, -41001, none⟩,
  ⟨-175, -39509, none⟩,
  ⟨-174, -37998, none⟩,
  ⟨-173, -36468, none⟩,
  ⟨-172, -34919, none⟩,
  ⟨-171, -33351, none⟩,
  ⟨-170, -31763, none⟩,
  ⟨-169, -30155, none⟩,
  ⟨-168, -28526, none⟩,
  ⟨-167, -26877, none⟩,
  ⟨-166, -25207, none⟩,
  ⟨-165, -23515, none⟩]

def pivot36 : Point := ⟨-164, -21802, none⟩

def rows37 : Staircase := cdfRows[
  ⟨-163, -20068, none⟩,
  ⟨-162, -18310, none⟩,
  ⟨-161, -16531, none⟩,
  ⟨-160, -14728, none⟩,
  ⟨-159, -12903, none⟩,
  ⟨-158, -11053, none⟩,
  ⟨-157, -9180, none⟩,
  ⟨-156, -7283, none⟩,
  ⟨-129, -6066, some ⟨-95024, 22423, 0, -29315⟩⟩,
  ⟨-128, 57263, none⟩,
  ⟨-101, 58587, some ⟨-127023, 16966, 1829, -27486⟩⟩,
  ⟨-85, 99150, some ⟨-142785, 8797, 3717, -25598⟩⟩,
  ⟨-74, 128904, some ⟨-149930, 2070, 4837, -24478⟩⟩,
  ⟨-65, 157927, some ⟨-153721, -43, 4537, -24774⟩⟩,
  ⟨-58, 181862, some ⟨-155951, -2383, 4477, -24639⟩⟩,
  ⟨-52, 202873, some ⟨-156748, -4786, 4298, -24618⟩⟩,
  ⟨-47, 220620, some ⟨-156830, -8295, 4491, -24132⟩⟩,
  ⟨-42, 238226, some ⟨-156114, -10769, 4388, -24029⟩⟩,
  ⟨-38, 252300, some ⟨-154883, -11083, 3817, -24574⟩⟩,
  ⟨-34, 266413, some ⟨-153546, -11427, 3355, -25007⟩⟩,
  ⟨-30, 280520, some ⟨-152107, -12279, 3074, -25217⟩⟩,
  ⟨-26, 294740, some ⟨-150376, -13280, 2843, -25365⟩⟩,
  ⟨-23, 305864, some ⟨-148951, -13617, 2624, -25556⟩⟩,
  ⟨-20, 317554, some ⟨-147515, -14122, 2464, -25674⟩⟩,
  ⟨-17, 327287, some ⟨-146125, -15404, 2441, -25590⟩⟩,
  ⟨-14, 336860, some ⟨-144500, -16761, 2423, -25495⟩⟩,
  ⟨-10, 350149, some ⟨-141925, -18348, 2355, -25431⟩⟩,
  ⟨-6, 363062, some ⟨-138998, -19780, 2272, -25394⟩⟩,
  ⟨-2, 376402, some ⟨-137165, -22470, 3201, -24241⟩⟩,
  ⟨3, 392050, some ⟨-134416, -25710, 4094, -23078⟩⟩,
  ⟨8, 407305, some ⟨-129511, -27803, 3798, -23200⟩⟩,
  ⟨15, 428107, some ⟨-121517, -29152, 3021, -23864⟩⟩,
  ⟨24, 452772, some ⟨-110667, -30511, 1927, -23851⟩⟩,
  ⟨36, 483474, some ⟨-95569, -33558, 452, -22182⟩⟩,
  ⟨53, 517920, some ⟨-78779, -33610, 1272, -23344⟩⟩,
  ⟨93, 575830, some ⟨-31479, -31030, -394, -21171⟩⟩]

end Draw5

open Draw5 in
def g5 : Staircase :=
  (.node rows0 pivot36
    rows37)

private def code : HeightCode :=
  ⟨253, 542, eval% encode upper4 4 (253) 542⟩

private theorem heights_valid : code.Valid upper4 4 := by
  apply HeightCode.valid_of_checkRange (k:=10) (by decide +kernel)
  iterate 4 all_goals apply HeightCode.joinRange
  all_goals as_aux_lemma => decide +kernel

private theorem rows_valid : g5.pass (packedPoint code box upper4 4 c d) = true := by
  iterate 4
    all_goals
      apply join_checks
      · as_aux_lemma => decide +kernel
  all_goals as_aux_lemma => decide +kernel

theorem check5 : g5.pass (pointPass box upper4 4 9 c d) = true :=
  check_draw heights_valid (by decide) (by decide) rows_valid

end Sharp.SmallMoments.Five.Box026
