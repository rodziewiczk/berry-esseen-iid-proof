module

public import UniformTail.Multi224.Strip224Hull1Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip224Hull1
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip224Hull1.txt"
private theorem count : cells.length = 15 := by decide +kernel
private def lookup (i : Fin 15) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 15) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 15 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(4/15), (15/56)⟩ ⟨(-83399/100000), (-1961/100000)⟩ (2727/20000) (93687/100000) (10511/25000) (34049/50000) (2727/20000) (411/5000) (215327266348284886451861018517188336074516816466347374957/158380545629098881828541656758747470638868741122400000000),
      ⟨(64725039/2500000), (196719021295375488013233701/309989919260000000000000000), (320312500/1575675311), (197975682036373602285677070948434338298585926403/9599418166897322966952661249800000000000000000), (2435791744725020543969150222637333951684073735409/71199288539121522255333759909000000000000000000)⟩⟩,
    slabs := [⟨⟨(-83399/100000), (-126079/200000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩, .leaf ⟨6, by decide⟩, .leaf ⟨9, by decide⟩, .leaf ⟨11, by decide⟩, .leaf ⟨12, by decide⟩, .leaf ⟨13, by decide⟩, .leaf ⟨14, by decide⟩]⟩,
      ⟨⟨(-126079/200000), (-1067/2500)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩, .leaf ⟨7, by decide⟩, .leaf ⟨9, by decide⟩, .leaf ⟨11, by decide⟩, .leaf ⟨12, by decide⟩, .leaf ⟨13, by decide⟩, .leaf ⟨14, by decide⟩]⟩,
      ⟨⟨(-1067/2500), (-1961/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩, .leaf ⟨8, by decide⟩, .leaf ⟨10, by decide⟩, .leaf ⟨11, by decide⟩, .leaf ⟨12, by decide⟩, .leaf ⟨13, by decide⟩, .leaf ⟨14, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(4/15), (15/56)⟩, ⟨(711859244714668009/1952200000000000000), (9560506209/20000000000)⟩, (3406581/2500000), (152469/100000), (314529/100000)⟩,
   ⟨(1536163643/3019251870), (18545283/12500000), (3530083/100000000)⟩, (64725039/2500000), (152393/100000), (313419/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip224Hull1
#print axioms Sharp.UniformTail.Strip224Hull1.hull_noisy
