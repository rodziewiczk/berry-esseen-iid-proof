module

public import UniformTail.Multi221.Strip221Hull8Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip221Hull8
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip221Hull8.txt"
private theorem count : cells.length = 8 := by decide +kernel
private def lookup (i : Fin 8) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 8) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 8 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(221/840), (37/140)⟩ ⟨(-2141/100000), (33343/25000)⟩ (2961/25000) (18919/20000) (5137/12500) (67911/100000) (2961/25000) (6877/100000) (241631955189325196993529644097719131640877156788623051/176065574215869462801348011876962987160318400000000000),
      ⟨(245619327/10000000), (206134349367388721713233701/308666486730000000000000000), (95275000/474779767), (36680327961639471416947502474367288991733/1823224385730646231991218750000000000000), (7185505459628240275814102537495443514939/207385539883182001143250000000000000000)⟩⟩,
    slabs := [⟨⟨(-2141/100000), (33343/25000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩, .leaf ⟨6, by decide⟩, .leaf ⟨7, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(221/840), (37/140)⟩, ⟨(711859244714668009/1952200000000000000), (2389220807/5000000000)⟩, (12927333/10000000), (18803/12500), (316769/100000)⟩,
   ⟨(46734129/100000000), (152152707/100000000), (310617/10000000)⟩, (245619327/10000000), (15047/10000), (315833/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip221Hull8
#print axioms Sharp.UniformTail.Strip221Hull8.hull_noisy
