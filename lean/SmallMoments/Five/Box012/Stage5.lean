module

public import SmallMoments.Five.Box012.Stage4
meta import SmallMoments.Five.Box012.Stage4
meta import Mathlib.Tactic.Eval

@[expose] public section
namespace Sharp.SmallMoments.Five.Box012
open Compact

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

namespace Draw5

def rows0 : Staircase := cdfRows[
  ⟨-200, -27898, none⟩,
  ⟨-199, -26781, none⟩,
  ⟨-198, -25650, none⟩,
  ⟨-197, -24506, none⟩,
  ⟨-196, -23348, none⟩,
  ⟨-195, -22177, none⟩,
  ⟨-194, -20991, none⟩,
  ⟨-193, -19792, none⟩,
  ⟨-192, -18578, none⟩,
  ⟨-191, -17350, none⟩,
  ⟨-190, -16107, none⟩,
  ⟨-189, -14849, none⟩,
  ⟨-188, -13576, none⟩,
  ⟨-187, -12287, none⟩,
  ⟨-186, -10983, none⟩,
  ⟨-185, -9663, none⟩,
  ⟨-184, -8326, none⟩,
  ⟨-183, -6974, none⟩,
  ⟨-182, -5605, none⟩,
  ⟨-181, -4219, none⟩,
  ⟨-180, -2816, none⟩,
  ⟨-132, -1987, some ⟨-90599, -28522, 10102, 4026⟩⟩,
  ⟨-106, 54609, some ⟨-107131, -18444, 0, -3576⟩⟩,
  ⟨-89, 89523, some ⟨-144379, -4617, 19391, -8670⟩⟩,
  ⟨-76, 122317, some ⟨-159204, -21440, 23430, 0⟩⟩,
  ⟨-64, 153309, some ⟨-173961, -49521, 32216, 18879⟩⟩,
  ⟨-51, 188426, some ⟨-192261, -168567, 52320, 97103⟩⟩,
  ⟨-42, 222452, some ⟨-155905, -167920, 14300, 81040⟩⟩,
  ⟨-36, 253429, some ⟨-146990, -138612, 0, 55461⟩⟩,
  ⟨-31, 274108, some ⟨-152282, -64235, 0, 6887⟩⟩,
  ⟨-27, 290803, some ⟨-153735, -56095, 381, 0⟩⟩,
  ⟨-24, 302707, some ⟨-152366, -56663, 0, 0⟩⟩,
  ⟨-21, 314852, some ⟨-152304, -41935, 649, -10006⟩⟩,
  ⟨-19, 324298, some ⟨-152904, -30724, 2122, -16992⟩⟩,
  ⟨-17, 332370, some ⟨-152082, -21386, 2932, -22171⟩⟩,
  ⟨-15, 339517, some ⟨-151554, -18017, 3477, -24336⟩⟩,
  ⟨-13, 344284, some ⟨-155368, -24739, 8421, -18832⟩⟩,
  ⟨-11, 350372, some ⟨-156341, -27679, 10847, -16161⟩⟩,
  ⟨-8, 360213, some ⟨-157889, -30571, 15784, -10983⟩⟩,
  ⟨-5, 370659, some ⟨-161415, -38914, 21493, -3413⟩⟩,
  ⟨-1, 381736, some ⟨-161133, -46439, 22647, 0⟩⟩,
  ⟨4, 395523, some ⟨-157524, -48135, 21926, 0⟩⟩,
  ⟨12, 413662, some ⟨-174060, -91879, 47635, 39881⟩⟩,
  ⟨27, 440874, some ⟨-174242, -148860, 52967, 73995⟩⟩,
  ⟨41, 490678, some ⟨-147556, -233497, 27191, 102470⟩⟩,
  ⟨54, 534080, some ⟨-96104, -81222, 0, 0⟩⟩,
  ⟨75, 576331, some ⟨-72520, -55703, 11363, -3760⟩⟩]

end Draw5

open Draw5 in
def g5 : Staircase :=
  rows0

private def code : HeightCode :=
  ⟨235, 527, eval% encode upper4 4 (235) 527⟩

private theorem heights_valid : code.Valid upper4 4 := by
  apply HeightCode.valid_of_checkRange (k:=10) (by decide +kernel)
  iterate 4 all_goals apply HeightCode.joinRange
  all_goals as_aux_lemma => decide +kernel

private theorem rows_valid : g5.pass (packedPoint code box upper4 4 c d) = true := by
  iterate 3
    all_goals
      apply join_checks
      · as_aux_lemma => decide +kernel
  all_goals as_aux_lemma => decide +kernel

theorem check5 : g5.pass (pointPass box upper4 4 9 c d) = true :=
  check_draw heights_valid (by decide) (by decide) rows_valid

end Sharp.SmallMoments.Five.Box012
