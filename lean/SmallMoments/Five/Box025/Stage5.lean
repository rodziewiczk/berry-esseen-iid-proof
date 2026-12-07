module

public import SmallMoments.Five.Box025.Stage4
meta import SmallMoments.Five.Box025.Stage4
meta import Mathlib.Tactic.Eval

@[expose] public section
namespace Sharp.SmallMoments.Five.Box025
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
  ⟨-62, -5361, none⟩,
  ⟨-53, -2823, some ⟨-92401, 18974, 723, -28592⟩⟩,
  ⟨-42, 50384, some ⟨-121945, 16391, 2164, -27151⟩⟩,
  ⟨-36, 92501, some ⟨-136510, 12625, 2647, -26668⟩⟩,
  ⟨-32, 124433, some ⟨-144688, 8572, 3130, -26185⟩⟩,
  ⟨-29, 144906, some ⟨-152636, -345, 6711, -22575⟩⟩,
  ⟨-27, 159541, some ⟨-154992, -2482, 6895, -22213⟩⟩,
  ⟨-25, 175197, some ⟨-156214, -3415, 6314, -22716⟩⟩,
  ⟨-24, 183474, some ⟨-156601, -3832, 5955, -23040⟩⟩,
  ⟨-23, 192147, some ⟨-156844, -4212, 5562, -23402⟩⟩,
  ⟨-22, 197726, some ⟨-157548, -4961, 5740, -23161⟩⟩,
  ⟨-21, 205900, some ⟨-159336, -6773, 7060, -21690⟩⟩,
  ⟨-20, 214617, some ⟨-160914, -10608, 8135, -20296⟩⟩,
  ⟨-19, 223262, some ⟨-160872, -11220, 7821, -20559⟩⟩,
  ⟨-18, 231967, some ⟨-160638, -11624, 7431, -20915⟩⟩,
  ⟨-17, 240730, some ⟨-160279, -12019, 7023, -21290⟩⟩,
  ⟨-16, 249542, some ⟨-159785, -12391, 6596, -21686⟩⟩,
  ⟨-15, 258396, some ⟨-159161, -12741, 6157, -22096⟩⟩,
  ⟨-14, 267308, some ⟨-158600, -13496, 5874, -22316⟩⟩,
  ⟨-13, 276237, some ⟨-157966, -14460, 5646, -22464⟩⟩,
  ⟨-12, 285161, some ⟨-157173, -15420, 5409, -22621⟩⟩,
  ⟨-11, 294060, some ⟨-156249, -16447, 5201, -22743⟩⟩,
  ⟨-10, 302914, some ⟨-155254, -17646, 5089, -22755⟩⟩,
  ⟨-9, 311726, some ⟨-154054, -18849, 4923, -22821⟩⟩,
  ⟨-8, 320503, some ⟨-152426, -19403, 4498, -23200⟩⟩,
  ⟨-7, 329214, some ⟨-151202, -21197, 4588, -22960⟩⟩,
  ⟨-6, 337851, some ⟨-149437, -22085, 4335, -23139⟩⟩,
  ⟨-5, 346416, some ⟨-147626, -23188, 4174, -23208⟩⟩,
  ⟨-4, 354879, some ⟨-146028, -24988, 4377, -22855⟩⟩,
  ⟨-3, 363202, some ⟨-144318, -26948, 4630, -22439⟩⟩,
  ⟨-2, 371370, some ⟨-142145, -28099, 4589, -22384⟩⟩,
  ⟨-1, 381191, some ⟨-139837, -29115, 4546, -22342⟩⟩,
  ⟨0, 389111, some ⟨-137205, -28955, 4286, -22616⟩⟩,
  ⟨1, 396879, some ⟨-135273, -29108, 4731, -22158⟩⟩,
  ⟨2, 404490, some ⟨-133510, -29384, 5251, -21615⟩⟩,
  ⟨3, 411944, some ⟨-131279, -29495, 5235, -21622⟩⟩,
  ⟨4, 419265, some ⟨-129021, -29633, 5180, -21665⟩⟩,
  ⟨5, 426463, some ⟨-126077, -29458, 4496, -22364⟩⟩,
  ⟨6, 433567, some ⟨-123353, -29416, 4086, -22777⟩⟩,
  ⟨8, 447586, some ⟨-117237, -29032, 2963, -23932⟩⟩,
  ⟨10, 461226, some ⟨-111304, -29018, 2319, -24478⟩⟩,
  ⟨13, 480826, some ⟨-103236, -30631, 2151, -24209⟩⟩,
  ⟨18, 509989, some ⟨-88037, -34834, 1742, -23417⟩⟩,
  ⟨26, 546113, some ⟨-58696, -40126, 339, -20776⟩⟩]

end Draw5

open Draw5 in
def g5 : Staircase :=
  rows0

private def code : HeightCode :=
  ⟨90, 207, eval% encode upper4 4 (90) 207⟩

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

end Sharp.SmallMoments.Five.Box025
