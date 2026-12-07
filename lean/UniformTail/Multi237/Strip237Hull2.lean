module

public import UniformTail.Multi237.Strip237Hull2Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip237Hull2
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip237Hull2.txt"
private theorem count : cells.length = 6 := by decide +kernel
private def lookup (i : Fin 6) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 6) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 6 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(79/280), (17/60)⟩ ⟨(-16481/20000), (-1299/100000)⟩ (6709/50000) (18713/20000) (20061/50000) (6573/10000) (6709/50000) (4361/50000) (12961/9600),
      ⟨(58538981/2500000), (18521582554933289322326017/36868652280000000000000000), (2687500/12790467), (13256851554918021372959907739657732966095671/610317185707042282505082384000000000000000), (63653424468446659190514188292144454119522139541/1904918436195573963660883686000000000000000000)⟩⟩,
    slabs := [⟨⟨(-16481/20000), (-1299/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(79/280), (17/60)⟩, ⟨(83402281756707328692867/228886400000000000000000), (4793612291/10000000000)⟩, (3080999/2500000), (9311/6250), (60223/20000)⟩,
   ⟨(76603468475/143497785808), (71145431/50000000), (840229/25000000)⟩, (58538981/2500000), (149079/100000), (14987/5000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip237Hull2
#print axioms Sharp.UniformTail.Strip237Hull2.hull_noisy
