module

public import UniformTail.Multi221.Strip221Hull3Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip221Hull3
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip221Hull3.txt"
private theorem count : cells.length = 8 := by decide +kernel
private def lookup (i : Fin 8) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 8) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 8 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(221/840), (37/140)⟩ ⟨(-83667/100000), (-107/5000)⟩ (13299/100000) (93907/100000) (42051/100000) (16917/25000) (13299/100000) (243/3125) (14817492469715994805226671327377904329766691617874968150807927/10805156428057887328272213467475927679670334113956800000000000),
      ⟨(260192023/10000000), (206134349367388721713233701/308666486730000000000000000), (12875000/63915453), (6753222767536179580170133417172454799793958821223/334443797484183966080404324029781250000000000000), (991662767088027220092146070315265877543389586673/28715001861800179639877835633500000000000000000)⟩⟩,
    slabs := [⟨⟨(-83667/100000), (-107/5000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩, .leaf ⟨6, by decide⟩, .leaf ⟨7, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(221/840), (37/140)⟩, ⟨(72694968610474829089/195220000000000000000), (4767213923/10000000000)⟩, (13694317/10000000), (152349/100000), (315247/100000)⟩,
   ⟨(2176487537/4486132475), (150328453/100000000), (1737311/50000000)⟩, (260192023/10000000), (152311/100000), (31469/10000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip221Hull3
#print axioms Sharp.UniformTail.Strip221Hull3.hull_noisy
