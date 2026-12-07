module

public import UniformTail.Multi230.Strip230Hull3Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip230Hull3
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip230Hull3.txt"
private theorem count : cells.length = 4 := by decide +kernel
private def lookup (i : Fin 4) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 4) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 4 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(23/84), (11/40)⟩ ⟨(-83399/100000), (-1961/100000)⟩ (6207/50000) (94161/100000) (499/1250) (13087/20000) (6207/50000) (7647/100000) (54240188232467541787033996616430438872108388333362553499439/40576373069997548902466465883453264189849269560800000000000),
      ⟨(235592837/10000000), (25506944169478431516176243/44651427750000000000000000), (343750/1669431), (5635607370832992903120342483812953359701287439/267404725112901941653750077750000000000000000), (9065017082220864716122995075825498845572489/264965102466180629559928722500000000000000)⟩⟩,
    slabs := [⟨⟨(-83399/100000), (-1961/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(23/84), (11/40)⟩, ⟨(86075734316437531965363/223508800000000000000000), (9487800821/20000000000)⟩, (12399623/10000000), (148217/100000), (152249/50000)⟩,
   ⟨(1517362619/3019251870), (146887827/100000000), (1586501/50000000)⟩, (235592837/10000000), (74157/50000), (303973/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip230Hull3
#print axioms Sharp.UniformTail.Strip230Hull3.hull_noisy
