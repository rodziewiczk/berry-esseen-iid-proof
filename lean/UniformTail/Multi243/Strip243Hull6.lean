module

public import UniformTail.Multi243.Strip243Hull6Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip243Hull6
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip243Hull6.txt"
private theorem count : cells.length = 5 := by decide +kernel
private def lookup (i : Fin 5) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 5) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 5 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(81/280), (61/210)⟩ ⟨(-13/1000), (61437/50000)⟩ (5489/50000) (94653/100000) (37349/100000) (15801/25000) (5489/50000) (7257/100000) (10315215374295200121111174766894256529134551438145467/7995609665900324704045364911990748950141003125000000),
      ⟨(99962971/5000000), (1279794492658625071219103309/2860087411440000000000000000), (4544500000/21448746333), (852865031029367968431505590612346554681707/38453475876455374264068000000000000000000), (675372357962379374374081806592793307840733/20129464073049517928028000000000000000000)⟩⟩,
    slabs := [⟨⟨(-13/1000), (61437/50000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(81/280), (61/210)⟩, ⟨(69820598821888108729/195220000000000000000), (9642064131/20000000000)⟩, (5261209/5000000), (71999/50000), (292597/100000)⟩,
   ⟨(51293891/100000000), (28502761/20000000), (1363387/50000000)⟩, (99962971/5000000), (71993/50000), (72863/25000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip243Hull6
#print axioms Sharp.UniformTail.Strip243Hull6.hull_noisy
