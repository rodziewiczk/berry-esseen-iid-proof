module

public import UniformTail.Multi205.Strip205Hull2Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip205Hull2
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip205Hull2.txt"
private theorem count : cells.length = 13 := by decide +kernel
private def lookup (i : Fin 13) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 13) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 13 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(41/168), (103/420)⟩ ⟨(-3517/100000), (5531/4000)⟩ (5683/50000) (19001/20000) (20943/50000) (34459/50000) (5683/50000) (2999/50000) (13445463099893296485765840185959856055514054436419/9310711450436817101528101742454172286100000000000),
      ⟨(11101339/400000), (2340597256203133713019103309/2710438157070000000000000000), (4081375000/21359689911), (31035704834789390338427005808180574287/1627089684490473861420000000000000000), (1337640063918687171866891282170142790605527/37007931589683546498205500000000000000000)⟩⟩,
    slabs := [⟨⟨(-3517/100000), (67379/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨7, by decide⟩, .leaf ⟨10, by decide⟩, .leaf ⟨11, by decide⟩, .leaf ⟨12, by decide⟩]⟩,
      ⟨⟨(67379/100000), (102827/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨5, by decide⟩, .leaf ⟨8, by decide⟩, .leaf ⟨10, by decide⟩, .leaf ⟨11, by decide⟩, .leaf ⟨12, by decide⟩]⟩,
      ⟨⟨(102827/100000), (5531/4000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨6, by decide⟩, .leaf ⟨9, by decide⟩, .leaf ⟨10, by decide⟩, .leaf ⟨11, by decide⟩, .leaf ⟨12, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(41/168), (103/420)⟩, ⟨(711859244714668009/1952200000000000000), (9487800821/20000000000)⟩, (584281/400000), (3791/2500), (331739/100000)⟩,
   ⟨(22238343/50000000), (10076223/6250000), (1565329/50000000)⟩, (11101339/400000), (3033/2000), (165163/50000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip205Hull2
#print axioms Sharp.UniformTail.Strip205Hull2.hull_noisy
