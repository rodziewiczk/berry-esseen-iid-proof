module

public import UniformTail.Multi225.Strip225Hull1Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip225Hull1
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip225Hull1.txt"
private theorem count : cells.length = 16 := by decide +kernel
private def lookup (i : Fin 16) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 16) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 16 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(15/56), (113/420)⟩ ⟨(-83399/100000), (-1961/100000)⟩ (2729/20000) (93667/100000) (4197/10000) (67907/100000) (2729/20000) (517/6250) (17988624250206619361530370543797513748256149330319229239449/13270523013153642056108667215476659340948958092005000000000),
      ⟨(10276891/400000), (1742665370132339691019103309/2793828019500000000000000000), (4336375000/21273177177), (294900511403414267913525938121703540909976846489/14261951085401329717189119057000000000000000000), (1219297151011007077256840683195922575641203061973/35745368113815124966302597237000000000000000000)⟩⟩,
    slabs := [⟨⟨(-83399/100000), (-126079/200000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩, .leaf ⟨6, by decide⟩, .leaf ⟨9, by decide⟩, .leaf ⟨12, by decide⟩, .leaf ⟨13, by decide⟩, .leaf ⟨14, by decide⟩, .leaf ⟨15, by decide⟩]⟩,
      ⟨⟨(-126079/200000), (-1067/2500)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩, .leaf ⟨7, by decide⟩, .leaf ⟨10, by decide⟩, .leaf ⟨12, by decide⟩, .leaf ⟨13, by decide⟩, .leaf ⟨14, by decide⟩, .leaf ⟨15, by decide⟩]⟩,
      ⟨⟨(-1067/2500), (-1961/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩, .leaf ⟨8, by decide⟩, .leaf ⟨11, by decide⟩, .leaf ⟨12, by decide⟩, .leaf ⟨13, by decide⟩, .leaf ⟨14, by decide⟩, .leaf ⟨15, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(15/56), (113/420)⟩, ⟨(711859244714668009/1952200000000000000), (9560506209/20000000000)⟩, (540889/400000), (38049/25000), (313777/100000)⟩,
   ⟨(1536163643/3019251870), (147852873/100000000), (1761503/50000000)⟩, (10276891/400000), (30457/20000), (312303/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip225Hull1
#print axioms Sharp.UniformTail.Strip225Hull1.hull_noisy
