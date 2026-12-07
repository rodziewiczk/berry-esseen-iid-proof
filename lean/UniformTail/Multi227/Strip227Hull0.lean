module

public import UniformTail.Multi227.Strip227Hull0Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip227Hull0
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip227Hull0.txt"
private theorem count : cells.length = 3 := by decide +kernel
private def lookup (i : Fin 3) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 3) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 3 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(227/840), (19/70)⟩ ⟨(-32967/20000), (-41699/50000)⟩ (9739/100000) (95447/100000) (38417/100000) (13137/20000) (9739/100000) (1481/25000) (21617787677840756939533624776675251718834999521417/16003742801611743385469168670433577614045000000000),
      ⟨(108221701/5000000), (62507924856120751437744567/103762549450000000000000000), (242250000/1194051551), (408606269666115187770918958748488132223/19232043412828897871500000000000000000), (2532320722133821845378414264490247184357/72493704657542629233500000000000000000)⟩⟩,
    slabs := [⟨⟨(-32967/20000), (-41699/50000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(227/840), (19/70)⟩, ⟨(711859244714668009/1952200000000000000), (9560506209/20000000000)⟩, (5695879/5000000), (29069/20000), (308837/100000)⟩,
   ⟨(6244711/12500000), (37907749/25000000), (631601/25000000)⟩, (108221701/5000000), (145287/100000), (307581/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip227Hull0
#print axioms Sharp.UniformTail.Strip227Hull0.hull_noisy
