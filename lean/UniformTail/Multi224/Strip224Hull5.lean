module

public import UniformTail.Multi224.Strip224Hull5Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip224Hull5
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip224Hull5.txt"
private theorem count : cells.length = 8 := by decide +kernel
private def lookup (i : Fin 8) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 8) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 8 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(4/15), (15/56)⟩ ⟨(-83399/100000), (-1961/100000)⟩ (3457/25000) (46793/50000) (19453/50000) (109/160) (3457/25000) (1027/12500) (132971/96000),
      ⟨(32230137/1250000), (196719021295375488013233701/309989919260000000000000000), (160156250/787445533), (5321705862030808784918814448685323076895015888623/263565810330182181340951047015400000000000000000), (1441093891356907318531271458016668643756903911433/42409071243671823959515393200600000000000000000)⟩⟩,
    slabs := [⟨⟨(-83399/100000), (-1961/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩, .leaf ⟨6, by decide⟩, .leaf ⟨7, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(4/15), (15/56)⟩, ⟨(19521102991018732441/48805000000000000000), (8968611613/20000000000)⟩, (1696323/1250000), (145397/100000), (78721/25000)⟩,
   ⟨(1002264469/2214213709), (107224332629/71748892904), (1789049/50000000)⟩, (32230137/1250000), (72699/50000), (313401/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip224Hull5
#print axioms Sharp.UniformTail.Strip224Hull5.hull_noisy
