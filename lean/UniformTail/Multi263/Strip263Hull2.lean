module

public import UniformTail.Multi263.Strip263Hull2Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip263Hull2
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip263Hull2.txt"
private theorem count : cells.length = 3 := by decide +kernel
private def lookup (i : Fin 3) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 3) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 3 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(263/840), (11/35)⟩ ⟨(2101/100000), (114131/100000)⟩ (5023/50000) (94821/100000) (17467/50000) (59011/100000) (5023/50000) (231/3125) (428973846041/350000000000),
      ⟨(10311243/625000), (94347158754203449913233701/324961536200000000000000000), (88000000/398556053), (2239541029789939675288300419359201161307/92778615758819789537200000000000000000), (14826405243221398141143043238646961717947/451992142698430056646000000000000000000)⟩⟩,
    slabs := [⟨⟨(2101/100000), (114131/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(263/840), (11/35)⟩, ⟨(1071859244714668009/3050312500000000000), (9705132011/20000000000)⟩, (542697/625000), (70461/50000), (272377/100000)⟩,
   ⟨(2783357/5000000), (33724397/25000000), (598609/25000000)⟩, (10311243/625000), (8811/6250), (135757/50000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip263Hull2
#print axioms Sharp.UniformTail.Strip263Hull2.hull_noisy
