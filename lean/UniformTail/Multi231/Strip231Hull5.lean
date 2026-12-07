module

public import UniformTail.Multi231.Strip231Hull5Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip231Hull5
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip231Hull5.txt"
private theorem count : cells.length = 4 := by decide +kernel
private def lookup (i : Fin 4) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 4) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 4 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(11/40), (29/105)⟩ ⟨(-83399/100000), (-1961/100000)⟩ (6973/50000) (18689/20000) (20633/50000) (33529/50000) (6973/50000) (271/3125) (11361/8000),
      ⟨(123410909/5000000), (1580452149221101484419103309/2816806703130000000000000000), (2204000000/10634542569), (128476884720394483856376672871878285849839/6165577124798749728414750000000000000000), (6785860916918865907475668481267263100387/202485401043995445597900000000000000000)⟩⟩,
    slabs := [⟨⟨(-83399/100000), (-1961/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(11/40), (29/105)⟩, ⟨(711859244714668009/1952200000000000000), (9560506209/20000000000)⟩, (6495311/5000000), (151061/100000), (7693/2500)⟩,
   ⟨(1489602351/2980747834), (36144141/25000000), (885391/25000000)⟩, (123410909/5000000), (37763/25000), (306293/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip231Hull5
#print axioms Sharp.UniformTail.Strip231Hull5.hull_noisy
