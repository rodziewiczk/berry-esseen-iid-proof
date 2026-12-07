module

public import SmallMoments.Five.Box000.Stage3
meta import SmallMoments.Five.Box000.Stage3
meta import Mathlib.Tactic.Eval

@[expose] public section
namespace Sharp.SmallMoments.Five.Box000
open Compact

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

namespace Draw4

def rows0 : Staircase := cdfRows[
  ⟨-176, -97073, some ⟨-57909, -107325, 38070, 54629⟩⟩,
  ⟨-139, -61929, some ⟨-150863, -722595, 135509, 502108⟩⟩,
  ⟨-132, -34522, some ⟨-82299, -745481, 63595, 522707⟩⟩,
  ⟨-128, -6289, some ⟨-21876, -550498, 0, 409069⟩⟩,
  ⟨-77, 22569, some ⟨-250376, -439525, 154493, 312105⟩⟩,
  ⟨-65, 33494, some ⟨-315888, -839347, 222345, 592583⟩⟩,
  ⟨-56, 69922, some ⟨-334534, -1374172, 242472, 949768⟩⟩,
  ⟨-53, 98666, some ⟨-313139, -1621413, 218281, 1103189⟩⟩,
  ⟨-51, 125634, some ⟨-279590, -1788298, 180811, 1200045⟩⟩,
  ⟨-50, 142211, some ⟨-243591, -1820672, 140821, 1208127⟩⟩,
  ⟨-49, 161102, some ⟨-206143, -1852845, 100575, 1218396⟩⟩,
  ⟨-48, 182377, some ⟨-167416, -1884629, 59978, 1230691⟩⟩,
  ⟨-47, 205905, some ⟨-109101, -1815009, 0, 1174188⟩⟩,
  ⟨-46, 224909, some ⟨-127081, -1733341, 0, 1109171⟩⟩,
  ⟨-45, 247288, some ⟨-96906, -998700, 0, 687551⟩⟩,
  ⟨-42, 266167, some ⟨-196661, -26777, 31990, 4907⟩⟩,
  ⟨-41, 268095, some ⟨-256061, -123780, 93942, 88894⟩⟩,
  ⟨-38, 268974, some ⟨-299226, -194756, 141646, 154573⟩⟩,
  ⟨-11, 274070, some ⟨-336503, -344664, 180096, 262479⟩⟩,
  ⟨8, 285212, some ⟨-387739, -597885, 231324, 437389⟩⟩,
  ⟨18, 300834, some ⟨-481519, -1085798, 324964, 772574⟩⟩,
  ⟨25, 329071, some ⟨-572141, -1778352, 401083, 1209228⟩⟩,
  ⟨30, 373077, some ⟨-635018, -2646288, 445012, 1735160⟩⟩,
  ⟨32, 407122, some ⟨-612641, -2978326, 412124, 1911423⟩⟩,
  ⟨33, 428322, some ⟨-628271, -3270031, 422915, 2088232⟩⟩,
  ⟨34, 452184, some ⟨-520143, -3067480, 310452, 1909654⟩⟩,
  ⟨35, 477478, some ⟨-372156, -2568381, 166138, 1541787⟩⟩,
  ⟨36, 503156, some ⟨-342934, -2397966, 126955, 1399893⟩⟩,
  ⟨37, 529797, some ⟨-212357, -1703465, 16884, 939725⟩⟩,
  ⟨39, 552153, some ⟨-120710, -99253, 0, 0⟩⟩,
  ⟨40, 554734, some ⟨-125974, -68398, 19227, 1968⟩⟩,
  ⟨41, 555670, some ⟨-143247, -81511, 49434, 35227⟩⟩,
  ⟨49, 556678, some ⟨-169336, -134891, 84832, 91116⟩⟩,
  ⟨79, 560146, some ⟨-189604, -226001, 106143, 155328⟩⟩,
  ⟨96, 565002, some ⟨-231777, -437303, 148699, 299228⟩⟩,
  ⟨107, 582715, some ⟨-308633, -906707, 216747, 594900⟩⟩,
  ⟨113, 605675, some ⟨-378474, -1478337, 269878, 930003⟩⟩,
  ⟨116, 630432, some ⟨-326500, -1529531, 207205, 904293⟩⟩,
  ⟨117, 643211, some ⟨-213068, -1112492, 103976, 607914⟩⟩,
  ⟨118, 652677, some ⟨-197975, -1118623, 91267, 601415⟩⟩,
  ⟨119, 660205, some ⟨-129839, -842080, 39490, 420133⟩⟩,
  ⟨120, 666471, some ⟨-67415, -542899, 760, 239027⟩⟩,
  ⟨248, 672028, some ⟨-9967, -39869, 10512, 0⟩⟩]

end Draw4

open Draw4 in
def g4 : Staircase :=
  rows0

def upper4 (h : ℤ) := g4.lookup h (cap 4 c box.rLo)

private def code : HeightCode :=
  ⟨408, 744, eval% encode upper3 3 (408) 744⟩

private theorem heights_valid : code.Valid upper3 3 := by
  apply HeightCode.valid_of_checkRange (k:=10) (by decide +kernel)
  iterate 4 all_goals apply HeightCode.joinRange
  all_goals as_aux_lemma => decide +kernel

private theorem rows_valid : g4.pass (packedPoint code box upper3 3 c d) = true := by
  iterate 3
    all_goals
      apply join_checks
      · as_aux_lemma => decide +kernel
  all_goals as_aux_lemma => decide +kernel

theorem check4 : g4.pass (pointPass box upper3 3 9 c d) = true :=
  check_draw heights_valid (by decide) (by decide) rows_valid

end Sharp.SmallMoments.Five.Box000
