module

public import UniformTail.Multi209.Strip209Hull1Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip209Hull1
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip209Hull1.txt"
private theorem count : cells.length = 5 := by decide +kernel
private def lookup (i : Fin 5) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 5) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 5 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(209/840), (1/4)⟩ ⟨(-16871/20000), (-879/25000)⟩ (497/4000) (94429/100000) (8563/20000) (34289/50000) (497/4000) (6883/100000) (791834459229730449247989391912591314363782399192965686753/555460950325211024967329489712572873370408389795000000000),
      ⟨(56371309/2000000), (11714117862163888405392081/14433756730000000000000000), (4687500/24157499), (777645330455295434954261285597602022718571745713/39005136688796916441507455758700000000000000000), (3575810221327170183743459673927283874108375787/99349010398750722133783230850000000000000000)⟩⟩,
    slabs := [⟨⟨(-16871/20000), (-879/25000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(209/840), (1/4)⟩, ⟨(711859244714668009/1952200000000000000), (1188112279/2500000000)⟩, (2966911/2000000), (153561/100000), (16307/5000)⟩,
   ⟨(3564227575/7065096464), (78798093/50000000), (842501/25000000)⟩, (56371309/2000000), (153679/100000), (40743/12500)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip209Hull1
#print axioms Sharp.UniformTail.Strip209Hull1.hull_noisy
