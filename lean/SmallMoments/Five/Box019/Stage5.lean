module

public import SmallMoments.Five.Box019.Stage4
meta import SmallMoments.Five.Box019.Stage4
meta import Mathlib.Tactic.Eval

@[expose] public section
namespace Sharp.SmallMoments.Five.Box019
open Compact

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

namespace Draw5

def rows0 : Staircase := cdfRows[
  ⟨-440, -42556, none⟩,
  ⟨-439, -42050, none⟩,
  ⟨-438, -41541, none⟩,
  ⟨-437, -41029, none⟩,
  ⟨-436, -40514, none⟩,
  ⟨-435, -39997, none⟩,
  ⟨-434, -39477, none⟩,
  ⟨-433, -38954, none⟩,
  ⟨-432, -38429, none⟩,
  ⟨-431, -37900, none⟩,
  ⟨-430, -37369, none⟩,
  ⟨-429, -36835, none⟩,
  ⟨-428, -36298, none⟩,
  ⟨-427, -35758, none⟩,
  ⟨-426, -35215, none⟩,
  ⟨-425, -34669, none⟩,
  ⟨-424, -34120, none⟩,
  ⟨-423, -33569, none⟩,
  ⟨-422, -33014, none⟩,
  ⟨-421, -32456, none⟩,
  ⟨-420, -31895, none⟩,
  ⟨-419, -31332, none⟩,
  ⟨-418, -30765, none⟩,
  ⟨-417, -30195, none⟩,
  ⟨-416, -29622, none⟩,
  ⟨-415, -29046, none⟩,
  ⟨-414, -28466, none⟩,
  ⟨-413, -27884, none⟩,
  ⟨-412, -27298, none⟩,
  ⟨-411, -26709, none⟩,
  ⟨-410, -26117, none⟩,
  ⟨-409, -25521, none⟩,
  ⟨-408, -24923, none⟩,
  ⟨-407, -24321, none⟩,
  ⟨-406, -23715, none⟩,
  ⟨-405, -23106, none⟩,
  ⟨-404, -22494, none⟩,
  ⟨-403, -21879, none⟩,
  ⟨-402, -21260, none⟩,
  ⟨-401, -20638, none⟩,
  ⟨-400, -20012, none⟩,
  ⟨-399, -19383, none⟩,
  ⟨-398, -18750, none⟩,
  ⟨-397, -18114, none⟩,
  ⟨-396, -17474, none⟩,
  ⟨-395, -16830, none⟩,
  ⟨-394, -16183, none⟩,
  ⟨-393, -15533, none⟩,
  ⟨-392, -14878, none⟩,
  ⟨-391, -14220, none⟩,
  ⟨-390, -13559, none⟩]

def pivot51 : Point := ⟨-389, -12893, none⟩

def rows52 : Staircase := cdfRows[
  ⟨-388, -12224, none⟩,
  ⟨-387, -11551, none⟩,
  ⟨-386, -10874, none⟩,
  ⟨-385, -10194, none⟩,
  ⟨-384, -9509, none⟩,
  ⟨-383, -8821, none⟩,
  ⟨-382, -8129, none⟩,
  ⟨-381, -7433, none⟩,
  ⟨-380, -6733, none⟩,
  ⟨-379, -6029, none⟩,
  ⟨-378, -5321, none⟩,
  ⟨-377, -4608, none⟩,
  ⟨-376, -3892, none⟩,
  ⟨-375, -3172, none⟩,
  ⟨-290, -2448, some ⟨-88620, 22478, 0, -29315⟩⟩,
  ⟨-231, 50576, some ⟨-120447, 17426, 2176, -27139⟩⟩,
  ⟨-195, 95140, some ⟨-135201, 7724, 3840, -25475⟩⟩,
  ⟨-170, 126523, some ⟨-143772, 4988, 4345, -24841⟩⟩,
  ⟨-152, 152345, some ⟨-148376, 3243, 4150, -25165⟩⟩,
  ⟨-138, 173638, some ⟨-151008, 1702, 3862, -25453⟩⟩,
  ⟨-126, 191238, some ⟨-152994, -122, 3867, -25437⟩⟩,
  ⟨-116, 208081, some ⟨-153750, -1269, 3520, -25689⟩⟩,
  ⟨-107, 222085, some ⟨-154311, -3179, 3484, -25566⟩⟩,
  ⟨-99, 234413, some ⟨-154561, -5461, 3601, -25258⟩⟩,
  ⟨-92, 245297, some ⟨-154796, -8311, 4054, -24568⟩⟩,
  ⟨-86, 254857, some ⟨-154506, -8847, 3927, -24650⟩⟩,
  ⟨-81, 262786, some ⟨-154170, -9323, 3813, -24725⟩⟩,
  ⟨-76, 270738, some ⟨-153770, -10403, 3800, -24648⟩⟩,
  ⟨-71, 278582, some ⟨-153315, -11448, 3820, -24541⟩⟩,
  ⟨-66, 286510, some ⟨-152586, -12194, 3673, -24625⟩⟩,
  ⟨-61, 294306, some ⟨-151865, -13255, 3651, -24559⟩⟩,
  ⟨-56, 302143, some ⟨-150959, -13848, 3502, -24659⟩⟩,
  ⟨-51, 310066, some ⟨-149926, -14362, 3319, -24799⟩⟩,
  ⟨-46, 317583, some ⟨-148922, -14923, 3226, -24845⟩⟩,
  ⟨-41, 325426, some ⟨-151664, -17827, 6143, -21686⟩⟩,
  ⟨-36, 333065, some ⟨-150832, -18866, 6073, -21669⟩⟩,
  ⟨-31, 340485, some ⟨-149667, -19102, 5725, -21998⟩⟩,
  ⟨-26, 347938, some ⟨-148405, -19322, 5372, -22332⟩⟩,
  ⟨-20, 357030, some ⟨-146542, -19524, 4777, -22911⟩⟩,
  ⟨-14, 365798, some ⟨-145000, -20520, 4569, -23036⟩⟩,
  ⟨-7, 376134, some ⟨-143054, -21889, 4397, -23093⟩⟩,
  ⟨1, 388140, some ⟨-140584, -23819, 4300, -23030⟩⟩,
  ⟨10, 401205, some ⟨-137042, -25209, 3919, -23295⟩⟩,
  ⟨19, 414277, some ⟨-133239, -26757, 3637, -23448⟩⟩,
  ⟨30, 429699, some ⟨-128108, -28547, 3313, -23623⟩⟩,
  ⟨43, 447061, some ⟨-121294, -28854, 2660, -24224⟩⟩,
  ⟨60, 468826, some ⟨-111698, -31526, 1789, -23522⟩⟩,
  ⟨82, 494852, some ⟨-99476, -34705, 1100, -21599⟩⟩,
  ⟨112, 525610, some ⟨-83246, -34817, -318, -20707⟩⟩,
  ⟨161, 565998, some ⟨-61422, -33626, 522, -22953⟩⟩]

end Draw5

open Draw5 in
def g5 : Staircase :=
  (.node rows0 pivot51
    rows52)

private def code : HeightCode :=
  ⟨513, 1155, eval% encode upper4 4 (513) 1155⟩

private theorem heights_valid : code.Valid upper4 4 := by
  apply HeightCode.valid_of_checkRange (k:=11) (by decide +kernel)
  iterate 5 all_goals apply HeightCode.joinRange
  all_goals as_aux_lemma => decide +kernel

private theorem rows_valid : g5.pass (packedPoint code box upper4 4 c d) = true := by
  iterate 4
    all_goals
      apply join_checks
      · as_aux_lemma => decide +kernel
  all_goals as_aux_lemma => decide +kernel

theorem check5 : g5.pass (pointPass box upper4 4 10 c d) = true :=
  check_draw heights_valid (by decide) (by decide) rows_valid

end Sharp.SmallMoments.Five.Box019
