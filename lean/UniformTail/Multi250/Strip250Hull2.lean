module

public import UniformTail.Multi250.Strip250Hull2Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip250Hull2
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip250Hull2.txt"
private theorem count : cells.length = 6 := by decide +kernel
private def lookup (i : Fin 6) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 6) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 6 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(25/84), (251/840)⟩ ⟨(-40369/50000), (-47/25000)⟩ (13467/100000) (23343/25000) (38641/100000) (63417/100000) (13467/100000) (2283/25000) (18477943890542688265006389573610424357158996083311/14606163809052762779576101210780115509830000000000),
      ⟨(52445301/2500000), (101731479009667923956282119/262157982660000000000000000), (298062500/1376034219), (486872126968425425985870040359337183661/22247253822326415099000000000000000000), (7717767256370346471518929253624450281577/239133914187950686821000000000000000000)⟩⟩,
    slabs := [⟨⟨(-40369/50000), (-47/25000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(25/84), (251/840)⟩, ⟨(279891758397321890321/727104000000000000000), (9614598189/20000000000)⟩, (2760279/2500000), (146869/100000), (288031/100000)⟩,
   ⟨(49764651/100000000), (68201819/50000000), (3271971/100000000)⟩, (52445301/2500000), (146971/100000), (286917/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip250Hull2
#print axioms Sharp.UniformTail.Strip250Hull2.hull_noisy
