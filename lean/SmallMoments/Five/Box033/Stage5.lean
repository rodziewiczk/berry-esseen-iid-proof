module

public import SmallMoments.Five.Box033.Stage4
meta import SmallMoments.Five.Box033.Stage4
meta import Mathlib.Tactic.Eval

@[expose] public section
namespace Sharp.SmallMoments.Five.Box033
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
  ⟨-53, 1251, none⟩,
  ⟨-52, 7852, none⟩,
  ⟨-51, 14673, none⟩,
  ⟨-50, 21723, none⟩,
  ⟨-49, 29009, none⟩,
  ⟨-41, 36113, some ⟨-141940, 10902, 2605, -26710⟩⟩,
  ⟨-35, 86071, some ⟨-151736, 5912, 2742, -26573⟩⟩]

def pivot34 : Point := ⟨-31, 120816, some ⟨-155611, 2031, 2828, -26487⟩⟩

def rows35 : Staircase := cdfRows[
  ⟨-28, 148054, some ⟨-157003, -522, 2757, -26514⟩⟩,
  ⟨-26, 166385, some ⟨-157318, -2302, 2663, -26460⟩⟩,
  ⟨-25, 175756, some ⟨-157326, -3000, 2593, -26472⟩⟩,
  ⟨-24, 184939, some ⟨-157195, -3861, 2544, -26449⟩⟩,
  ⟨-23, 194101, some ⟨-156951, -4734, 2497, -26423⟩⟩,
  ⟨-22, 201820, some ⟨-156222, -6745, 2592, -26160⟩⟩,
  ⟨-21, 210885, some ⟨-155583, -7835, 2562, -26100⟩⟩,
  ⟨-20, 219920, some ⟨-155106, -8152, 2441, -26194⟩⟩,
  ⟨-19, 228827, some ⟨-154044, -9617, 2453, -26060⟩⟩,
  ⟨-18, 236079, some ⟨-153257, -11885, 2759, -25565⟩⟩,
  ⟨-17, 244584, some ⟨-154014, -17566, 4273, -23578⟩⟩,
  ⟨-16, 252911, some ⟨-153335, -19109, 4449, -23273⟩⟩,
  ⟨-15, 261222, some ⟨-151928, -19379, 4164, -23536⟩⟩,
  ⟨-14, 269539, some ⟨-150705, -19856, 3998, -23662⟩⟩,
  ⟨-13, 277817, some ⟨-149295, -20286, 3807, -23817⟩⟩,
  ⟨-12, 286075, some ⟨-147727, -20668, 3596, -23996⟩⟩,
  ⟨-11, 294340, some ⟨-145859, -20897, 3323, -24250⟩⟩,
  ⟨-10, 302558, some ⟨-143898, -21122, 3074, -24480⟩⟩,
  ⟨-9, 310737, some ⟨-141863, -21385, 2850, -24682⟩⟩,
  ⟨-8, 318856, some ⟨-139765, -21722, 2657, -24847⟩⟩,
  ⟨-7, 326911, some ⟨-137650, -22195, 2507, -24958⟩⟩,
  ⟨-6, 334829, some ⟨-135457, -22723, 2377, -25044⟩⟩,
  ⟨-5, 342670, some ⟨-133223, -24173, 2395, -24905⟩⟩,
  ⟨-4, 350419, some ⟨-130815, -25535, 2427, -24760⟩⟩,
  ⟨-3, 358791, some ⟨-128381, -26203, 2429, -24702⟩⟩,
  ⟨-2, 367302, some ⟨-125798, -27267, 2447, -24595⟩⟩,
  ⟨-1, 375261, some ⟨-123154, -28091, 2453, -24520⟩⟩,
  ⟨0, 385095, some ⟨-120412, -28977, 2462, -24438⟩⟩,
  ⟨1, 392875, some ⟨-117624, -29222, 2416, -24410⟩⟩,
  ⟨3, 406776, some ⟨-111545, -30335, 2077, -24012⟩⟩,
  ⟨6, 426148, some ⟨-102485, -30792, 1658, -23705⟩⟩,
  ⟨10, 449619, some ⟨-90172, -32134, 705, -22785⟩⟩,
  ⟨16, 479880, some ⟨-74380, -34430, 0, -22027⟩⟩,
  ⟨33, 534624, some ⟨-26660, -27103, -1341, -22901⟩⟩]

end Draw5

open Draw5 in
def g5 : Staircase :=
  (.node rows0 pivot34
    rows35)

private def code : HeightCode :=
  ⟨97, 202, eval% encode upper4 4 (97) 202⟩

private theorem heights_valid : code.Valid upper4 4 := by
  apply HeightCode.valid_of_checkRange (k:=8) (by decide +kernel)
  iterate 2 all_goals apply HeightCode.joinRange
  all_goals as_aux_lemma => decide +kernel

private theorem rows_valid : g5.pass (packedPoint code box upper4 4 c d) = true := by
  iterate 4
    all_goals
      apply join_checks
      · as_aux_lemma => decide +kernel
  all_goals as_aux_lemma => decide +kernel

theorem check5 : g5.pass (pointPass box upper4 4 8 c d) = true :=
  check_draw heights_valid (by decide) (by decide) rows_valid

end Sharp.SmallMoments.Five.Box033
