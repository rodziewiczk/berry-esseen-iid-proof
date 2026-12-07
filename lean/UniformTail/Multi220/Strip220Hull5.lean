module

public import UniformTail.Multi220.Strip220Hull5Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip220Hull5
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip220Hull5.txt"
private theorem count : cells.length = 4 := by decide +kernel
private def lookup (i : Fin 4) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 4) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 4 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(11/42), (221/840)⟩ ⟨(-83667/100000), (-107/5000)⟩ (6069/50000) (2946/3125) (8913/25000) (32859/50000) (6069/50000) (721/10000) (132971/96000),
      ⟨(127542117/5000000), (1883895291212538196519103309/2773976162580000000000000000), (2137484375/10673310879), (9277568373461323609947607796730351548932094272704355921102463/446095534149612430712836634004947495061033000000000000000000), (207140122540669043489516934103202654464328608381673871647110973/5915824967267450891731810120929641026396923000000000000000000)⟩⟩,
    slabs := [⟨⟨(-83667/100000), (-107/5000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(11/42), (221/840)⟩, ⟨(1239025825575897012889/2908416000000000000000), (4444136143/10000000000)⟩, (6712743/5000000), (69073/50000), (312619/100000)⟩,
   ⟨(4167023699/8805754933), (216308285353/142212356576), (797481/25000000)⟩, (127542117/5000000), (8637/6250), (1947/625)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip220Hull5
#print axioms Sharp.UniformTail.Strip220Hull5.hull_noisy
