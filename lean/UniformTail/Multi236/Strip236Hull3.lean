module

public import UniformTail.Multi236.Strip236Hull3Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip236Hull3
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip236Hull3.txt"
private theorem count : cells.length = 8 := by decide +kernel
private def lookup (i : Fin 8) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 8) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 8 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(59/210), (79/280)⟩ ⟨(-16481/20000), (-1299/100000)⟩ (523/4000) (93757/100000) (39803/100000) (65551/100000) (523/4000) (8373/100000) (315610337309216925388174793231550684568964237542760892/240172443893124705933063502973386351124997933876953125),
      ⟨(231276873/10000000), (161258522457322553213233701/315029760500000000000000000), (992437500/4738991341), (24593658254655969887545702704474762355199788429/1145680085177821378277172717000000000000000000), (977259625763826769431587826594933507206173744717/29151785418493704079855228851000000000000000000)⟩⟩,
    slabs := [⟨⟨(-16481/20000), (-1299/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩, .leaf ⟨6, by decide⟩, .leaf ⟨7, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(59/210), (79/280)⟩, ⟨(86075734316437531965363/223508800000000000000000), (9521936877/20000000000)⟩, (12172467/10000000), (4637/3125), (300967/100000)⟩,
   ⟨(314088499/609651129), (17900997/12500000), (3285891/100000000)⟩, (231276873/10000000), (148371/100000), (75027/25000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip236Hull3
#print axioms Sharp.UniformTail.Strip236Hull3.hull_noisy
