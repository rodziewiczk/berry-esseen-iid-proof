module

public import UniformTail.Multi224.Strip224Hull2Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip224Hull2
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip224Hull2.txt"
private theorem count : cells.length = 8 := by decide +kernel
private def lookup (i : Fin 8) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 8) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 8 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(4/15), (15/56)⟩ ⟨(-83399/100000), (-1961/100000)⟩ (13529/100000) (93749/100000) (41827/100000) (67551/100000) (13529/100000) (8071/100000) (87553606123980921492444113440791017663083721487560892629/64419238050284947252633850876381063934867604014800000000),
      ⟨(4009779/156250), (196719021295375488013233701/309989919260000000000000000), (320312500/1576108177), (161048095125712368131584627190952659837169010037/7879809145289720448484677079000000000000000000), (715655077946628309735501626077839799405536371131/20888911343712789940356058573000000000000000000)⟩⟩,
    slabs := [⟨⟨(-83399/100000), (-1961/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩, .leaf ⟨6, by decide⟩, .leaf ⟨7, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(4/15), (15/56)⟩, ⟨(711859244714668009/1952200000000000000), (4767213923/10000000000)⟩, (211041/156250), (151957/100000), (62523/20000)⟩,
   ⟨(4427534589/8972264950), (148521313/100000000), (3503581/100000000)⟩, (4009779/156250), (75967/50000), (312249/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip224Hull2
#print axioms Sharp.UniformTail.Strip224Hull2.hull_noisy
