module

public import UniformTail.Multi207.Strip207Hull5Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip207Hull5
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip207Hull5.txt"
private theorem count : cells.length = 14 := by decide +kernel
private def lookup (i : Fin 14) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 14) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 14 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(69/280), (26/105)⟩ ⟨(-3517/100000), (69413/50000)⟩ (368/3125) (47407/50000) (21277/50000) (6943/10000) (368/3125) (6281/100000) (237459778250636485929783769072209395181778946719/165607334480988210478098222014319149441015625000),
      ⟨(275844489/10000000), (2276842603386054310819103309/2719264607010000000000000000), (128375000/666877113), (141318258757109939607977149452219007523/7404163958470285157340000000000000000), (84043219182247828235649707710289919439237/2348583623998294448936625000000000000000)⟩⟩,
    slabs := [⟨⟨(-3517/100000), (135309/200000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩, .leaf ⟨7, by decide⟩, .leaf ⟨9, by decide⟩, .leaf ⟨11, by decide⟩, .leaf ⟨12, by decide⟩, .leaf ⟨13, by decide⟩]⟩,
      ⟨⟨(135309/200000), (69413/50000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨6, by decide⟩, .leaf ⟨8, by decide⟩, .leaf ⟨10, by decide⟩, .leaf ⟨11, by decide⟩, .leaf ⟨12, by decide⟩, .leaf ⟨13, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(69/280), (26/105)⟩, ⟨(711859244714668009/1952200000000000000), (9487800821/20000000000)⟩, (14518131/10000000), (153041/100000), (82733/25000)⟩,
   ⟨(5552251/12500000), (6385749/4000000), (50307/1562500)⟩, (275844489/10000000), (30631/20000), (164863/50000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip207Hull5
#print axioms Sharp.UniformTail.Strip207Hull5.hull_noisy
