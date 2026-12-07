module

public import UniformTail.Multi234.Strip234Hull4Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip234Hull4
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip234Hull4.txt"
private theorem count : cells.length = 9 := by decide +kernel
private def lookup (i : Fin 9) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 9) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 9 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(39/140), (47/168)⟩ ⟨(-16481/20000), (-1299/100000)⟩ (13563/100000) (2922/3125) (37053/100000) (66237/100000) (13563/100000) (4287/50000) (355291257414271321874417745402524085696122971454894094819152134451647/269228243028909672838038486839302567940587936817010778195872000000000),
      ⟨(47691463/2000000), (1502316636922982381119103309/2827957522950000000000000000), (4442968750/21295598499), (2804460864884475758729567571242735082714457675177195606207/132563519846119547205584315720873535083250000000000000000), (16143094406438286302196492245647564442015268354290204068379/482383595533739097003796676077063439990250000000000000000)⟩⟩,
    slabs := [⟨⟨(-16481/20000), (-1299/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩, .leaf ⟨6, by decide⟩, .leaf ⟨7, by decide⟩, .leaf ⟨8, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(39/140), (47/168)⟩, ⟨(7570696161468772625729/18177600000000000000000), (905775561/2000000000)⟩, (2510077/2000000), (142007/100000), (151871/50000)⟩,
   ⟨(4193571851/8888272286), (105155549971/72462044880), (1710661/50000000)⟩, (47691463/2000000), (142107/100000), (60539/20000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip234Hull4
#print axioms Sharp.UniformTail.Strip234Hull4.hull_noisy
