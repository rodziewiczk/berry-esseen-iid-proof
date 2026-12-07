module

public import UniformTail.Multi258.Strip258Hull3Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip258Hull3
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip258Hull3.txt"
private theorem count : cells.length = 4 := by decide +kernel
private def lookup (i : Fin 4) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 4) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 4 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(43/140), (37/120)⟩ ⟨(1407/100000), (58079/50000)⟩ (2051/20000) (18957/20000) (35461/100000) (12009/20000) (2051/20000) (3679/50000) (256090257322121425580172079956124614899458198235443/206231146677665516411717276903863987524120000000000),
      ⟨(172885161/10000000), (135505556331147079245586187/415624530150000000000000000), (95968750/438893181), (12030150222863821790683507819392065938907/508527948632720444290500000000000000000), (437583605848402584337303498114939742927/13271029825358884123050000000000000000)⟩⟩,
    slabs := [⟨⟨(1407/100000), (58079/50000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(43/140), (37/120)⟩, ⟨(1071859244714668009/3050312500000000000), (9705132011/20000000000)⟩, (9099219/10000000), (35359/25000), (138681/50000)⟩,
   ⟨(54590193/100000000), (27350199/20000000), (1234091/50000000)⟩, (172885161/10000000), (35379/25000), (276321/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip258Hull3
#print axioms Sharp.UniformTail.Strip258Hull3.hull_noisy
