module

public import UniformTail.Multi264.Strip264Hull0Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip264Hull0
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip264Hull0.txt"
private theorem count : cells.length = 3 := by decide +kernel
private def lookup (i : Fin 3) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 3) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 3 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(11/35), (53/168)⟩ ⟨(-75883/50000), (-38651/50000)⟩ (9279/100000) (95197/100000) (216/625) (14631/25000) (9279/100000) (6883/100000) (684595073521/560000000000),
      ⟨(19591679/1250000), (829901779716791348119103309/2927643037200000000000000000), (9523437500/43124788917), (250475336026055916568066827653599002817/10229939625698701524000000000000000000), (17859520860033809265044185657156041560431/541077923255206372812000000000000000000)⟩⟩,
    slabs := [⟨⟨(-75883/50000), (-38651/50000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(11/35), (53/168)⟩, ⟨(1071859244714668009/3050312500000000000), (9705132011/20000000000)⟩, (1031141/1250000), (140327/100000), (271201/100000)⟩,
   ⟨(56717569/100000000), (135434973/100000000), (2211363/100000000)⟩, (19591679/1250000), (7021/5000), (135101/50000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip264Hull0
#print axioms Sharp.UniformTail.Strip264Hull0.hull_noisy
