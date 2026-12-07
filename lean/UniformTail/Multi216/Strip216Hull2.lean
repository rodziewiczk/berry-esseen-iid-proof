module

public import UniformTail.Multi216.Strip216Hull2Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip216Hull2
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip216Hull2.txt"
private theorem count : cells.length = 7 := by decide +kernel
private def lookup (i : Fin 7) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 7) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 7 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(9/35), (31/120)⟩ ⟨(-16871/20000), (-879/25000)⟩ (13489/100000) (11733/12500) (541/1250) (13877/20000) (13489/100000) (7823/100000) (11361/8000),
      ⟨(55072621/2000000), (25984944055671389622326017/35813307240000000000000000), (1937500/9751059), (51804662461857014376337230100901124959782897661/2557517647870220486435291658000000000000000000), (1489807708454139845665526713028659796608563364177/42656468062610561999240764914000000000000000000)⟩⟩,
    slabs := [⟨⟨(-16871/20000), (-879/25000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩, .leaf ⟨6, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(9/35), (31/120)⟩, ⟨(711859244714668009/1952200000000000000), (9487800821/20000000000)⟩, (2898559/2000000), (154809/100000), (323007/100000)⟩,
   ⟨(18118161811/35325482320), (38150179/25000000), (3572861/100000000)⟩, (55072621/2000000), (154779/100000), (322041/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip216Hull2
#print axioms Sharp.UniformTail.Strip216Hull2.hull_noisy
