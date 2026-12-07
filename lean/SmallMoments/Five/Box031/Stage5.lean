module

public import SmallMoments.Five.Box031.Stage4
meta import SmallMoments.Five.Box031.Stage4
meta import Mathlib.Tactic.Eval

@[expose] public section
namespace Sharp.SmallMoments.Five.Box031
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
  ⟨-50, -6261, some ⟨-102922, 22074, 788, -28527⟩⟩,
  ⟨-49, 29009, none⟩,
  ⟨-48, 36538, none⟩,
  ⟨-47, 44317, none⟩,
  ⟨-46, 52355, none⟩,
  ⟨-38, 58237, some ⟨-137047, 11599, 3696, -25619⟩⟩,
  ⟨-31, 114234, some ⟨-149830, 7942, 3137, -26178⟩⟩,
  ⟨-26, 151371, some ⟨-156507, 0, 4430, -24885⟩⟩,
  ⟨-22, 182122, some ⟨-159860, -8166, 5930, -22704⟩⟩,
  ⟨-19, 207165, some ⟨-159490, -9586, 5140, -23376⟩⟩,
  ⟨-16, 235103, some ⟨-157893, -10646, 4145, -24282⟩⟩,
  ⟨-14, 253278, some ⟨-156533, -11498, 3691, -24665⟩⟩,
  ⟨-12, 268756, some ⟨-155045, -13222, 3594, -24619⟩⟩,
  ⟨-10, 285749, some ⟨-153560, -15333, 3904, -24133⟩⟩,
  ⟨-8, 303142, some ⟨-151512, -18592, 4232, -23533⟩⟩,
  ⟨-6, 320047, some ⟨-148739, -22612, 4598, -22832⟩⟩,
  ⟨-4, 336388, some ⟨-144622, -25967, 4513, -22638⟩⟩,
  ⟨-1, 363540, some ⟨-136942, -28851, 3832, -23078⟩⟩,
  ⟨2, 386303, some ⟨-128375, -28462, 2735, -24208⟩⟩,
  ⟨6, 414934, some ⟨-118144, -28823, 2432, -24481⟩⟩,
  ⟨11, 447660, some ⟨-104727, -31693, 2182, -24032⟩⟩,
  ⟨19, 490499, some ⟨-76632, -39315, 1093, -22259⟩⟩]

end Draw5

open Draw5 in
def g5 : Staircase :=
  rows0

private def code : HeightCode :=
  ⟨83, 197, eval% encode upper4 4 (83) 197⟩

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

end Sharp.SmallMoments.Five.Box031
