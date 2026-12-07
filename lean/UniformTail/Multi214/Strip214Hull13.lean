module

public import UniformTail.Multi214.Strip214Hull13Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip214Hull13
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip214Hull13.txt"
private theorem count : cells.length = 5 := by decide +kernel
private def lookup (i : Fin 5) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 5) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 5 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(107/420), (43/168)⟩ ⟨(-3517/100000), (77321/100000)⟩ (12229/100000) (94523/100000) (42063/100000) (34207/50000) (12229/100000) (3391/50000) (22277130918774207395134544238789857821745096264491/15895231634878746347531958751835636425926000000000),
      ⟨(16467737/625000), (2060633880893776403119103309/2749289681250000000000000000), (8398437500/42658384671), (2119364276116043400424973415863901356537/108720665864797641637500000000000000000), (357755875862537178649675448818587624847/10177207119189020137500000000000000000)⟩⟩,
    slabs := [⟨⟨(-3517/100000), (77321/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(107/420), (43/168)⟩, ⟨(711859244714668009/1952200000000000000), (9521936877/20000000000)⟩, (866723/625000), (152261/100000), (161323/50000)⟩,
   ⟨(9028399/20000000), (77663023/50000000), (3268969/100000000)⟩, (16467737/625000), (30443/20000), (160937/50000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip214Hull13
#print axioms Sharp.UniformTail.Strip214Hull13.hull_noisy
