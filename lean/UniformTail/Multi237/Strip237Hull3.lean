module

public import UniformTail.Multi237.Strip237Hull3Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip237Hull3
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip237Hull3.txt"
private theorem count : cells.length = 5 := by decide +kernel
private def lookup (i : Fin 5) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 5) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 5 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(79/280), (17/60)⟩ ⟨(-16481/20000), (-1299/100000)⟩ (6411/50000) (46929/50000) (39437/100000) (64871/100000) (6411/50000) (8231/100000) (914473810045175668019703370496040885196199775182011744899347/697748595534736770054301635852205738654063804723350000000000),
      ⟨(227283073/10000000), (18521582554933289322326017/36868652280000000000000000), (456875/2177631), (1550552434521637266787336968560457197009030677163/71876101864917943425413960514000000000000000000), (506393726048135450776819631950199477312134779359/15068198607439813366353089058000000000000000000)⟩⟩,
    slabs := [⟨⟨(-16481/20000), (-1299/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(79/280), (17/60)⟩, ⟨(9129527952355849485027/22982295578560000000000), (9521936877/20000000000)⟩, (11962267/10000000), (73793/50000), (149213/50000)⟩,
   ⟨(314088499/609651129), (71518737/50000000), (8041/250000)⟩, (227283073/10000000), (29539/20000), (37261/12500)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip237Hull3
#print axioms Sharp.UniformTail.Strip237Hull3.hull_noisy
