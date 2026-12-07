module

public import UniformTail.Multi255.Strip255Hull1Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip255Hull1
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip255Hull1.txt"
private theorem count : cells.length = 5 := by decide +kernel
private def lookup (i : Fin 5) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 5) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 5 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(17/56), (32/105)⟩ ⟨(-4993/6250), (379/100000)⟩ (3267/25000) (46737/50000) (9461/25000) (62353/100000) (3267/25000) (9111/100000) (1183337644280779686866869495617121421628533283385213/946890064837260445932516900968014960066350000000000),
      ⟨(200014577/10000000), (1010828549776148658019103309/2899931033790000000000000000), (292000000/1334796309), (6312600432248402972883446006453433067109/281862388176309571380750000000000000000), (10421065309858094799226347584632537875517/324398923895014771629750000000000000000)⟩⟩,
    slabs := [⟨⟨(-4993/6250), (379/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(17/56), (32/105)⟩, ⟨(20547733671374782980027/53188400000000000000000), (9689869391/20000000000)⟩, (10527083/10000000), (36431/25000), (141441/50000)⟩,
   ⟨(6376217/12500000), (2693563/2000000), (98251/3125000)⟩, (200014577/10000000), (29163/20000), (281957/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip255Hull1
#print axioms Sharp.UniformTail.Strip255Hull1.hull_noisy
