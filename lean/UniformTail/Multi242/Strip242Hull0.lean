module

public import UniformTail.Multi242.Strip242Hull0Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip242Hull0
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip242Hull0.txt"
private theorem count : cells.length = 3 := by decide +kernel
private def lookup (i : Fin 3) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 3) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 3 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(121/420), (81/280)⟩ ⟨(-162019/100000), (-20601/25000)⟩ (9843/100000) (23801/25000) (18387/50000) (12601/20000) (9843/100000) (3251/50000) (8831936920713989132953721986030254546526986724469783/6823115696676448370750777985112078442554200000000000),
      ⟨(23950963/1250000), (144848761108296085813233701/317401559580000000000000000), (1007437500/4779576767), (284354852644553071075095992762750089128347/12657684190810704185959000000000000000000), (66977426709089102563353052598122203991451/1969457176248390418527000000000000000000)⟩⟩,
    slabs := [⟨⟨(-162019/100000), (-20601/25000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(121/420), (81/280)⟩, ⟨(69820598821888108729/195220000000000000000), (9642064131/20000000000)⟩, (1260577/1250000), (142853/100000), (292691/100000)⟩,
   ⟨(13092477/25000000), (144345307/100000000), (2457617/100000000)⟩, (23950963/1250000), (2857/2000), (73009/25000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip242Hull0
#print axioms Sharp.UniformTail.Strip242Hull0.hull_noisy
