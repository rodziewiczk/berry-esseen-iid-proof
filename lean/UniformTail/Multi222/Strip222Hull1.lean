module

public import UniformTail.Multi222.Strip222Hull1Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip222Hull1
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip222Hull1.txt"
private theorem count : cells.length = 16 := by decide +kernel
private def lookup (i : Fin 16) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 16) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 16 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(37/140), (223/840)⟩ ⟨(-83399/100000), (-1961/100000)⟩ (6847/50000) (2928/3125) (42417/100000) (68427/100000) (6847/50000) (8151/100000) (8200664213778119431354445940974026935395499612771915871816979/5997260976578676816438148038706177245437925924619200000000000),
      ⟨(263057109/10000000), (166067552613223526756282119/252908596710000000000000000), (8599437500/42528165309), (113584488192777970008298258308829114496930415239/5561951543188544574608504418375000000000000000), (40372939876869946150699180515298535824222407131/1176732316983927178200536149762500000000000000)⟩⟩,
    slabs := [⟨⟨(-83399/100000), (-1067/2500)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩, .leaf ⟨6, by decide⟩, .leaf ⟨8, by decide⟩, .leaf ⟨10, by decide⟩, .leaf ⟨12, by decide⟩, .leaf ⟨13, by decide⟩, .leaf ⟨14, by decide⟩, .leaf ⟨15, by decide⟩]⟩,
      ⟨⟨(-1067/2500), (-1961/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩, .leaf ⟨7, by decide⟩, .leaf ⟨9, by decide⟩, .leaf ⟨11, by decide⟩, .leaf ⟨12, by decide⟩, .leaf ⟨13, by decide⟩, .leaf ⟨14, by decide⟩, .leaf ⟨15, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(37/140), (223/840)⟩, ⟨(711859244714668009/1952200000000000000), (2389220807/5000000000)⟩, (13845111/10000000), (76547/50000), (158413/50000)⟩,
   ⟨(901690417/1794452990), (149307347/100000000), (3564251/100000000)⟩, (263057109/10000000), (1531/1000), (63103/20000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip222Hull1
#print axioms Sharp.UniformTail.Strip222Hull1.hull_noisy
