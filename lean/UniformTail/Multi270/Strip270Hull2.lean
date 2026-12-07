module

public import UniformTail.Multi270.Strip270Hull2Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip270Hull2
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip270Hull2.txt"
private theorem count : cells.length = 3 := by decide +kernel
private def lookup (i : Fin 3) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 3) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 3 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(9/28), (271/840)⟩ ⟨(677/20000), (55671/50000)⟩ (4869/50000) (23721/25000) (34253/100000) (57603/100000) (4869/50000) (371/5000) (2023022176727/1680000000000),
      ⟨(154446497/10000000), (719187593535553141519103309/2945113538220000000000000000), (9637437500/43089492159), (83740518225077966598629606999054035609189/3374187416800927002087000000000000000000), (165854702198735607032193167362181426603089/5091698107157026570359000000000000000000)⟩⟩,
    slabs := [⟨⟨(677/20000), (55671/50000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(9/28), (271/840)⟩, ⟨(1071859244714668009/3050312500000000000), (4872200803/10000000000)⟩, (8128763/10000000), (140391/100000), (265719/100000)⟩,
   ⟨(7150427/12500000), (132403073/100000000), (2291401/100000000)⟩, (154446497/10000000), (17549/12500), (33129/12500)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip270Hull2
#print axioms Sharp.UniformTail.Strip270Hull2.hull_noisy
