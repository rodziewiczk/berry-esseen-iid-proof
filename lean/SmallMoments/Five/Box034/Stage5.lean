module

public import SmallMoments.Five.Box034.Stage4
meta import SmallMoments.Five.Box034.Stage4
meta import Mathlib.Tactic.Eval

@[expose] public section
namespace Sharp.SmallMoments.Five.Box034
open Compact

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

namespace Draw5

def rows0 : Staircase := cdfRows[
  ⟨-200, -115843, none⟩,
  ⟨-199, -114726, none⟩,
  ⟨-198, -113595, none⟩,
  ⟨-197, -112451, none⟩,
  ⟨-196, -111293, none⟩,
  ⟨-195, -110122, none⟩,
  ⟨-194, -108936, none⟩,
  ⟨-193, -107737, none⟩,
  ⟨-192, -106523, none⟩,
  ⟨-191, -105295, none⟩,
  ⟨-190, -104052, none⟩,
  ⟨-189, -102794, none⟩,
  ⟨-188, -101521, none⟩,
  ⟨-187, -100232, none⟩,
  ⟨-186, -98928, none⟩,
  ⟨-185, -97608, none⟩,
  ⟨-184, -96271, none⟩,
  ⟨-183, -94919, none⟩,
  ⟨-182, -93550, none⟩,
  ⟨-181, -92164, none⟩,
  ⟨-180, -90761, none⟩,
  ⟨-179, -89340, none⟩,
  ⟨-178, -87902, none⟩,
  ⟨-177, -86447, none⟩,
  ⟨-176, -84973, none⟩,
  ⟨-175, -83481, none⟩,
  ⟨-174, -81970, none⟩,
  ⟨-173, -80440, none⟩,
  ⟨-172, -78891, none⟩,
  ⟨-171, -77323, none⟩,
  ⟨-170, -75735, none⟩,
  ⟨-169, -74127, none⟩,
  ⟨-168, -72498, none⟩,
  ⟨-167, -70849, none⟩,
  ⟨-166, -69179, none⟩,
  ⟨-165, -67487, none⟩,
  ⟨-164, -65774, none⟩,
  ⟨-163, -64040, none⟩]

def pivot38 : Point := ⟨-162, -62282, none⟩

def rows39 : Staircase := cdfRows[
  ⟨-161, -60503, none⟩,
  ⟨-160, -58700, none⟩,
  ⟨-159, -56875, none⟩,
  ⟨-158, -55025, none⟩,
  ⟨-157, -53152, none⟩,
  ⟨-156, -51255, none⟩,
  ⟨-155, -49333, none⟩,
  ⟨-154, -47386, none⟩,
  ⟨-153, -45413, none⟩,
  ⟨-152, -43415, none⟩,
  ⟨-125, -43010, some ⟨-128273, 33349, 0, -29315⟩⟩,
  ⟨-124, 24609, none⟩,
  ⟨-123, 27532, none⟩,
  ⟨-122, 30495, none⟩,
  ⟨-121, 33497, none⟩,
  ⟨-120, 36538, none⟩,
  ⟨-119, 39619, none⟩,
  ⟨-97, 41584, some ⟨-150918, 5279, 3822, -25493⟩⟩,
  ⟨-81, 99259, some ⟨-158609, -925, 3748, -25489⟩⟩,
  ⟨-70, 139210, some ⟨-159641, -4713, 3324, -25598⟩⟩,
  ⟨-62, 168536, some ⟨-158858, -7788, 3094, -25572⟩⟩,
  ⟨-56, 190486, some ⟨-157369, -10254, 2948, -25512⟩⟩,
  ⟨-51, 207286, some ⟨-155799, -10662, 2659, -25767⟩⟩,
  ⟨-46, 224869, some ⟨-153933, -11881, 2486, -25838⟩⟩,
  ⟨-41, 242532, some ⟨-151440, -13823, 2388, -25775⟩⟩,
  ⟨-37, 256426, some ⟨-148935, -15608, 2326, -25688⟩⟩,
  ⟨-33, 271007, some ⟨-145346, -18658, 2351, -25409⟩⟩,
  ⟨-29, 282689, some ⟨-142423, -20019, 2318, -25328⟩⟩,
  ⟨-25, 295487, some ⟨-140125, -20691, 2322, -25268⟩⟩,
  ⟨-20, 311388, some ⟨-137086, -21785, 2336, -25163⟩⟩,
  ⟨-15, 327335, some ⟨-133572, -23330, 2117, -24760⟩⟩,
  ⟨-10, 343071, some ⟨-128118, -26459, 677, -22913⟩⟩,
  ⟨-4, 361466, some ⟨-122050, -28801, 0, -21972⟩⟩,
  ⟨3, 383021, some ⟨-115488, -29741, 371, -22323⟩⟩,
  ⟨12, 409179, some ⟨-106783, -30504, 1603, -23609⟩⟩,
  ⟨25, 442170, some ⟨-91112, -32433, 965, -22976⟩⟩,
  ⟨48, 486636, some ⟨-63930, -32962, -1216, -21273⟩⟩]

end Draw5

open Draw5 in
def g5 : Staircase :=
  (.node rows0 pivot38
    rows39)

private def code : HeightCode :=
  ⟨208, 493, eval% encode upper4 4 (208) 493⟩

private theorem heights_valid : code.Valid upper4 4 := by
  apply HeightCode.valid_of_checkRange (k:=9) (by decide +kernel)
  iterate 3 all_goals apply HeightCode.joinRange
  all_goals as_aux_lemma => decide +kernel

private theorem rows_valid : g5.pass (packedPoint code box upper4 4 c d) = true := by
  iterate 4
    all_goals
      apply join_checks
      · as_aux_lemma => decide +kernel
  all_goals as_aux_lemma => decide +kernel

theorem check5 : g5.pass (pointPass box upper4 4 9 c d) = true :=
  check_draw heights_valid (by decide) (by decide) rows_valid

end Sharp.SmallMoments.Five.Box034
