module

public import SmallMoments.Five.Box023.Stage4
meta import SmallMoments.Five.Box023.Stage4
meta import Mathlib.Tactic.Eval

@[expose] public section
namespace Sharp.SmallMoments.Five.Box023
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
  ⟨-402, -21260, none⟩]

def pivot39 : Point := ⟨-401, -20638, none⟩

def rows40 : Staircase := cdfRows[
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
  ⟨-390, -13559, none⟩,
  ⟨-389, -12893, none⟩,
  ⟨-388, -12224, none⟩,
  ⟨-387, -11551, none⟩,
  ⟨-386, -10874, none⟩,
  ⟨-385, -10194, none⟩,
  ⟨-384, -9509, none⟩,
  ⟨-383, -8821, none⟩,
  ⟨-382, -8129, none⟩,
  ⟨-243, -7617, some ⟨-86971, -125222, -10486, 41045⟩⟩,
  ⟨-170, 71792, some ⟨-25552, -218938, -131941, 183061⟩⟩,
  ⟨-137, 154072, some ⟨1076, -227499, -208751, 248157⟩⟩,
  ⟨-121, 191495, some ⟨-58398, -128746, -139103, 145240⟩⟩,
  ⟨-112, 214194, some ⟨-81788, -104113, -101907, 100797⟩⟩,
  ⟨-105, 227470, some ⟨-100972, -85354, -61698, 55487⟩⟩,
  ⟨-99, 236176, some ⟨-132076, -38884, -18176, 340⟩⟩,
  ⟨-94, 244643, some ⟨-130154, -40347, -17825, 0⟩⟩,
  ⟨-89, 252979, some ⟨-128446, -40633, -18097, 0⟩⟩,
  ⟨-85, 259577, some ⟨-127005, -40880, -18303, 0⟩⟩,
  ⟨-81, 266076, some ⟨-125226, -41624, -18394, 0⟩⟩,
  ⟨-77, 270301, some ⟨-126874, -45399, -15214, 0⟩⟩,
  ⟨-72, 277886, some ⟨-129720, -66102, -2906, 0⟩⟩,
  ⟨-63, 285668, some ⟨-129349, -153127, 0, 44869⟩⟩,
  ⟨-36, 299377, some ⟨-107149, -184674, -26262, 79447⟩⟩,
  ⟨2, 340691, some ⟨-44011, -242216, -97033, 155771⟩⟩,
  ⟨36, 401559, some ⟨26545, -274511, -164768, 215191⟩⟩,
  ⟨67, 457814, some ⟨-955, -153995, -106740, 111509⟩⟩,
  ⟨125, 506509, some ⟨-57912, -64477, -6203, 0⟩⟩,
  ⟨236, 587490, some ⟨30208, -113662, -68565, 65637⟩⟩]

end Draw5

open Draw5 in
def g5 : Staircase :=
  (.node rows0 pivot39
    rows40)

private def code : HeightCode :=
  ⟨588, 1183, eval% encode upper4 4 (588) 1183⟩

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

end Sharp.SmallMoments.Five.Box023
