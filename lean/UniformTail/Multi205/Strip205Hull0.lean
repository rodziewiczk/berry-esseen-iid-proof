module

public import UniformTail.Multi205.Strip205Hull0Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip205Hull0
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip205Hull0.txt"
private theorem count : cells.length = 2 := by decide +kernel
private def lookup (i : Fin 2) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 2) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 2 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(41/168), (103/420)⟩ ⟨(-164477/100000), (-42177/50000)⟩ (3751/50000) (48339/50000) (39777/100000) (68237/100000) (3751/50000) (2017/50000) (90083954890389649115923605207070604982574998299/62055880913489158623478936867599213487500000000),
      ⟨(243606087/10000000), (2340597256203133713019103309/2710438157070000000000000000), (816275000/4317897591), (7005421389683341130303334590074239035801/349526398470799134809700000000000000000), (1371641875157837209182221205729429972180973/36793357019298935681330250000000000000000)⟩⟩,
    slabs := [⟨⟨(-164477/100000), (-42177/50000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(41/168), (103/420)⟩, ⟨(711859244714668009/1952200000000000000), (9487800821/20000000000)⟩, (12821373/10000000), (18451/12500), (331743/100000)⟩,
   ⟨(607123/1250000), (165939031/100000000), (208849/10000000)⟩, (243606087/10000000), (147613/100000), (82633/25000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip205Hull0
#print axioms Sharp.UniformTail.Strip205Hull0.hull_noisy
