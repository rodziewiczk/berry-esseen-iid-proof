module

public import UniformTail.Multi233.Strip233Hull0Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip233Hull0
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip233Hull0.txt"
private theorem count : cells.length = 3 := by decide +kernel
private def lookup (i : Fin 3) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 3) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 3 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(233/840), (39/140)⟩ ⟨(-16411/10000), (-41427/50000)⟩ (5167/50000) (95099/100000) (38273/100000) (65031/100000) (5167/50000) (81/1250) (1577928620026116706190679414487585352124648606824833/1189249260987291236385094052883360675503160000000000),
      ⟨(105341491/5000000), (169793525149335786913233701/313807265730000000000000000), (20515625/99393413), (909500424363895949304303200549343608473/42209071208662296088500000000000000000), (161568665317319260425439726705319714093/4701538294732241758031250000000000000)⟩⟩,
    slabs := [⟨⟨(-16411/10000), (-41427/50000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(233/840), (39/140)⟩, ⟨(69820598821888108729/195220000000000000000), (9595314011/20000000000)⟩, (5544289/5000000), (72581/50000), (151311/50000)⟩,
   ⟨(50333443/100000000), (73995777/50000000), (164689/6250000)⟩, (105341491/5000000), (29059/20000), (301929/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip233Hull0
#print axioms Sharp.UniformTail.Strip233Hull0.hull_noisy
