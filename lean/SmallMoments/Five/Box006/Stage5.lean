module

public import SmallMoments.Five.Box006.Stage4
meta import SmallMoments.Five.Box006.Stage4
meta import Mathlib.Tactic.Eval

@[expose] public section
namespace Sharp.SmallMoments.Five.Box006
open Compact

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

namespace Draw5

def rows0 : Staircase := cdfRows[
  ⟨-502, -43542, some ⟨-19426, -243189, -36855, 146163⟩⟩,
  ⟨-417, 65984, some ⟨151522, -577232, -291848, 505484⟩⟩,
  ⟨-248, 105344, some ⟨-129362, -369034, 0, 205079⟩⟩,
  ⟨-130, 200158, some ⟨42822, -1021191, -185639, 682049⟩⟩,
  ⟨-85, 288765, some ⟨307191, -1565484, -473276, 1126025⟩⟩,
  ⟨-69, 327968, some ⟨260649, -1113366, -426241, 820708⟩⟩,
  ⟨-62, 341445, some ⟨116997, -619775, -273494, 453296⟩⟩,
  ⟨-58, 347438, some ⟨-6550, -287217, -143382, 199873⟩⟩,
  ⟨-56, 350824, some ⟨-52240, -193720, -92969, 119413⟩⟩,
  ⟨-55, 351418, some ⟨-79924, -134460, -63656, 72068⟩⟩,
  ⟨-54, 352710, some ⟨-96207, -102655, -46011, 45303⟩⟩,
  ⟨-53, 353916, some ⟨-101721, -98574, -38450, 36821⟩⟩,
  ⟨-52, 355064, some ⟨-111565, -76273, -28529, 20647⟩⟩,
  ⟨-51, 355567, some ⟨-116545, -66487, -23108, 12588⟩⟩,
  ⟨-50, 356490, some ⟨-119822, -61078, -19216, 7277⟩⟩,
  ⟨-49, 357383, some ⟨-122461, -56997, -15949, 2945⟩⟩,
  ⟨-48, 358251, some ⟨-124091, -51772, -14474, 0⟩⟩,
  ⟨-47, 359159, some ⟨-123913, -53086, -14134, 0⟩⟩,
  ⟨-46, 360070, some ⟨-123694, -53324, -14115, 0⟩⟩,
  ⟨-45, 360982, some ⟨-123463, -52979, -14268, 0⟩⟩,
  ⟨-44, 361812, some ⟨-124387, -53235, -13201, 0⟩⟩,
  ⟨-43, 362658, some ⟨-127338, -54788, -9918, 0⟩⟩,
  ⟨-42, 363487, some ⟨-129584, -56424, -7252, 0⟩⟩,
  ⟨-41, 364296, some ⟨-130268, -56994, -6310, 0⟩⟩,
  ⟨-40, 365105, some ⟨-130224, -57154, -6148, 0⟩⟩,
  ⟨-39, 365898, some ⟨-131169, -57326, -5083, 0⟩⟩,
  ⟨-38, 366681, some ⟨-131543, -57885, -4427, 0⟩⟩,
  ⟨-37, 367457, some ⟨-131782, -58426, -3897, 0⟩⟩,
  ⟨-36, 368240, some ⟨-132225, -58879, -3203, 0⟩⟩,
  ⟨-35, 369160, some ⟨-133683, -59405, -1566, 0⟩⟩,
  ⟨-34, 370022, some ⟨-134595, -60235, -339, 0⟩⟩,
  ⟨-33, 370796, some ⟨-134699, -60471, -15, 0⟩⟩,
  ⟨-32, 371518, some ⟨-134436, -60789, 0, 0⟩⟩,
  ⟨-31, 372265, some ⟨-134269, -60753, 0, 0⟩⟩,
  ⟨-30, 373000, some ⟨-134080, -60778, 0, 0⟩⟩,
  ⟨-29, 373720, some ⟨-133822, -61016, 0, 0⟩⟩,
  ⟨-27, 375169, some ⟨-133432, -61095, 0, 0⟩⟩,
  ⟨-25, 376587, some ⟨-132909, -61550, 0, 0⟩⟩,
  ⟨-22, 378712, some ⟨-132391, -61687, 0, 147⟩⟩,
  ⟨101, 381152, some ⟨-134764, -388015, 0, 216894⟩⟩,
  ⟨218, 481314, some ⟨96859, -1133309, -215086, 736490⟩⟩,
  ⟨441, 575126, some ⟨-62563, -181048, 0, 85493⟩⟩]

end Draw5

open Draw5 in
def g5 : Staircase :=
  rows0

private def code : HeightCode :=
  ⟨1113, 2287, eval% encode upper4 4 (1113) 2287⟩

private theorem heights_valid : code.Valid upper4 4 := by
  apply HeightCode.valid_of_checkRange (k:=12) (by decide +kernel)
  iterate 6 all_goals apply HeightCode.joinRange
  all_goals as_aux_lemma => decide +kernel

private theorem rows_valid : g5.pass (packedPoint code box upper4 4 c d) = true := by
  iterate 3
    all_goals
      apply join_checks
      · as_aux_lemma => decide +kernel
  all_goals as_aux_lemma => decide +kernel

theorem check5 : g5.pass (pointPass box upper4 4 11 c d) = true :=
  check_draw heights_valid (by decide) (by decide) rows_valid

end Sharp.SmallMoments.Five.Box006
