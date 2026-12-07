module

public import UniformTail.Multi278.Strip278Hull1Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip278Hull1
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip278Hull1.txt"
private theorem count : cells.length = 3 := by decide +kernel
private def lookup (i : Fin 3) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 3) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 3 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(139/420), (93/280)⟩ ⟨(281/5000), (21647/20000)⟩ (117/1250) (4749/5000) (33633/100000) (55961/100000) (117/1250) (7411/100000) (3307527551989/2800000000000),
      ⟨(143038023/10000000), (64877025994137281413233701/329687351910000000000000000), (4262500/18798213), (2630085353680701371644411701390953862911/102761400388824507555750000000000000000), (4652945959225588459810450900563176544739/143936984289436016736750000000000000000)⟩⟩,
    slabs := [⟨⟨(281/5000), (21647/20000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(139/420), (93/280)⟩, ⟨(1071859244714668009/3050312500000000000), (4892295639/10000000000)⟩, (7528317/10000000), (140111/100000), (258553/100000)⟩,
   ⟨(29506209/50000000), (506643/390625), (434513/20000000)⟩, (143038023/10000000), (14013/10000), (257771/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip278Hull1
#print axioms Sharp.UniformTail.Strip278Hull1.hull_noisy
