module

public import UniformTail.Multi218.Strip218Hull7Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip218Hull7
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip218Hull7.txt"
private theorem count : cells.length = 11 := by decide +kernel
private def lookup (i : Fin 11) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 11) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 11 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(109/420), (73/280)⟩ ⟨(-2141/100000), (26987/20000)⟩ (5971/50000) (47299/50000) (41661/100000) (68519/100000) (5971/50000) (1703/25000) (851357054604527023872159624557464082096944593299/614791267715240141115144192394802257054375000000),
      ⟨(25249993/1000000), (71923252928133985137744567/102439006250000000000000000), (472218750/2372631499), (983666028344384225784230707831683611287/49555262027250876662500000000000000000), (1007854162319915345235792965435926117539/28962904011240530832812500000000000000)⟩⟩,
    slabs := [⟨⟨(-2141/100000), (66397/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨6, by decide⟩, .leaf ⟨8, by decide⟩, .leaf ⟨9, by decide⟩, .leaf ⟨10, by decide⟩]⟩,
      ⟨⟨(66397/100000), (26987/20000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨5, by decide⟩, .leaf ⟨7, by decide⟩, .leaf ⟨8, by decide⟩, .leaf ⟨9, by decide⟩, .leaf ⟨10, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(109/420), (73/280)⟩, ⟨(711859244714668009/1952200000000000000), (596849923/1250000000)⟩, (1328947/1000000), (37897/25000), (64127/20000)⟩,
   ⟨(369069/800000), (153587059/100000000), (1578949/50000000)⟩, (25249993/1000000), (37889/25000), (159649/50000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip218Hull7
#print axioms Sharp.UniformTail.Strip218Hull7.hull_noisy
