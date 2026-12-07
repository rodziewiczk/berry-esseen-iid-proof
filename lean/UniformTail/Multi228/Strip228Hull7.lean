module

public import UniformTail.Multi228.Strip228Hull7Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip228Hull7
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip228Hull7.txt"
private theorem count : cells.length = 8 := by decide +kernel
private def lookup (i : Fin 8) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 8) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 8 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(19/70), (229/840)⟩ ⟨(-981/50000), (129901/100000)⟩ (5793/50000) (94601/100000) (19879/50000) (16597/25000) (5793/50000) (7019/100000) (1737415360150743365638521858812992347983745192433/1292110807358360158383370128375552501700000000000),
      ⟨(115069149/5000000), (150960763056747326156282119/255039192450000000000000000), (1748987500/8556874263), (12921108073583601583833701283755525017/622391627180168821500000000000000000), (2798289166967771170481358074924997821/81655090197541754250000000000000000)⟩⟩,
    slabs := [⟨⟨(-981/50000), (129901/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩, .leaf ⟨6, by decide⟩, .leaf ⟨7, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(19/70), (229/840)⟩, ⟨(711859244714668009/1952200000000000000), (9595314011/20000000000)⟩, (6056271/5000000), (147973/100000), (154403/50000)⟩,
   ⟨(2408129/5000000), (74466027/50000000), (596657/20000000)⟩, (115069149/5000000), (18497/12500), (30773/10000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip228Hull7
#print axioms Sharp.UniformTail.Strip228Hull7.hull_noisy
