module

public import SmallMoments.Five.Box018.Stage4
meta import SmallMoments.Five.Box018.Stage4
meta import Mathlib.Tactic.Eval

@[expose] public section
namespace Sharp.SmallMoments.Five.Box018
open Compact

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

namespace Draw5

def rows0 : Staircase := cdfRows[
  ⟨-200, -42556, none⟩,
  ⟨-199, -41439, none⟩,
  ⟨-198, -40308, none⟩,
  ⟨-197, -39164, none⟩,
  ⟨-196, -38006, none⟩,
  ⟨-195, -36835, none⟩,
  ⟨-194, -35649, none⟩,
  ⟨-193, -34450, none⟩,
  ⟨-192, -33236, none⟩,
  ⟨-191, -32008, none⟩,
  ⟨-190, -30765, none⟩,
  ⟨-189, -29507, none⟩,
  ⟨-188, -28234, none⟩,
  ⟨-187, -26945, none⟩,
  ⟨-186, -25641, none⟩,
  ⟨-185, -24321, none⟩,
  ⟨-184, -22984, none⟩,
  ⟨-183, -21632, none⟩,
  ⟨-182, -20263, none⟩,
  ⟨-181, -18877, none⟩,
  ⟨-180, -17474, none⟩,
  ⟨-179, -16053, none⟩,
  ⟨-178, -14615, none⟩,
  ⟨-177, -13160, none⟩,
  ⟨-176, -11686, none⟩,
  ⟨-175, -10194, none⟩,
  ⟨-132, -10126, some ⟨-84804, 5655, 496, -21337⟩⟩,
  ⟨-104, 55660, some ⟨-112692, 19746, 345, -28970⟩⟩,
  ⟨-87, 97477, some ⟨-135503, 8799, 6036, -23279⟩⟩,
  ⟨-75, 130676, some ⟨-148283, 706, 9680, -19635⟩⟩,
  ⟨-66, 153625, some ⟨-155581, -4612, 11784, -17146⟩⟩,
  ⟨-58, 178435, some ⟨-163271, -23708, 16473, -4940⟩⟩,
  ⟨-51, 202089, some ⟨-163214, -28578, 13816, -4441⟩⟩,
  ⟨-45, 223401, some ⟨-160159, -27161, 8823, -8721⟩⟩,
  ⟨-40, 241555, some ⟨-157252, -20876, 5071, -15113⟩⟩,
  ⟨-35, 259745, some ⟨-158215, -14692, 4956, -20930⟩⟩,
  ⟨-31, 274592, some ⟨-158339, -13855, 4977, -22758⟩⟩,
  ⟨-27, 289500, some ⟨-157478, -14633, 4710, -23385⟩⟩,
  ⟨-23, 304499, some ⟨-156086, -15878, 4363, -23628⟩⟩,
  ⟨-20, 315731, some ⟨-154827, -16815, 4128, -23785⟩⟩,
  ⟨-17, 326941, some ⟨-153415, -17758, 3917, -23918⟩⟩,
  ⟨-14, 338025, some ⟨-151842, -18740, 3729, -24024⟩⟩,
  ⟨-11, 346691, some ⟨-151256, -21325, 4827, -22710⟩⟩,
  ⟨-8, 357293, some ⟨-153894, -28832, 9393, -17519⟩⟩,
  ⟨-4, 371396, some ⟨-151703, -30623, 10166, -16597⟩⟩,
  ⟨0, 384054, some ⟨-148128, -32020, 9411, -16824⟩⟩,
  ⟨5, 399760, some ⟨-144759, -36871, 10225, -14216⟩⟩,
  ⟨10, 414990, some ⟨-143250, -42686, 13857, -8437⟩⟩,
  ⟨17, 434706, some ⟨-136812, -46419, 13087, -7129⟩⟩,
  ⟨26, 459646, some ⟨-127012, -52689, 11399, -4466⟩⟩,
  ⟨36, 487318, some ⟨-110546, -59866, 3991, -4557⟩⟩,
  ⟨48, 519791, some ⟨-96046, -37774, 1397, -21397⟩⟩,
  ⟨66, 556715, some ⟨-72458, -39501, 1691, -20845⟩⟩,
  ⟨109, 609713, some ⟨-27653, -47694, 1688, -9378⟩⟩]

end Draw5

open Draw5 in
def g5 : Staircase :=
  rows0

private def code : HeightCode :=
  ⟨269, 561, eval% encode upper4 4 (269) 561⟩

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

end Sharp.SmallMoments.Five.Box018
