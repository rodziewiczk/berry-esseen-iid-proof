module

public import UniformTail.Multi252.Strip252Hull3Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip252Hull3
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip252Hull3.txt"
private theorem count : cells.length = 5 := by decide +kernel
private def lookup (i : Fin 5) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 5) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 5 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(3/10), (253/840)⟩ ⟨(-189/100000), (118639/100000)⟩ (1311/12500) (18951/20000) (36061/100000) (30637/50000) (1311/12500) (911/12500) (1616742620448703088285981523575808304523846861161/1282681068698598624011425744854681950225000000000),
      ⟨(182767327/10000000), (913423056363014240712917/2455636680000000000000000), (9281937500/42973008183), (7329606106849134994351004256312468287/317495579021485998000000000000000000), (761259289205693625925235465373439895939/22912704875952945438000000000000000000)⟩⟩,
    slabs := [⟨⟨(-189/100000), (118639/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(3/10), (253/840)⟩, ⟨(69820598821888108729/195220000000000000000), (9666763839/20000000000)⟩, (9619333/10000000), (142199/100000), (28313/10000)⟩,
   ⟨(666567/1250000), (139063653/100000000), (2555537/100000000)⟩, (182767327/10000000), (71071/50000), (70551/25000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip252Hull3
#print axioms Sharp.UniformTail.Strip252Hull3.hull_noisy
