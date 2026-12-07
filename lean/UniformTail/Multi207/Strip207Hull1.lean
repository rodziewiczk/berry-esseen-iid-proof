module

public import UniformTail.Multi207.Strip207Hull1Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip207Hull1
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip207Hull1.txt"
private theorem count : cells.length = 5 := by decide +kernel
private def lookup (i : Fin 5) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 5) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 5 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(69/280), (26/105)⟩ ⟨(-16871/20000), (-879/25000)⟩ (5919/50000) (5919/6250) (421/1000) (33891/50000) (5919/50000) (259/4000) (96855967968203531787319993658808006187496365830409376687377/67461521372689046808135801162303630064725666223249218750000),
      ⟨(70413411/2500000), (2276842603386054310819103309/2719264607010000000000000000), (8216000000/42672991473), (4111940350335332376876848832749935546802326322179/206260759604777283379380087145500000000000000000), (24443615326193899651813222615960860968191996081813/670657806539570212706069263855500000000000000000)⟩⟩,
    slabs := [⟨⟨(-16871/20000), (-879/25000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(69/280), (26/105)⟩, ⟨(711859244714668009/1952200000000000000), (9487800821/20000000000)⟩, (3705969/2500000), (18999/12500), (16307/5000)⟩,
   ⟨(3564227575/7065096464), (39845233/25000000), (3235847/100000000)⟩, (70413411/2500000), (152107/100000), (40743/12500)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip207Hull1
#print axioms Sharp.UniformTail.Strip207Hull1.hull_noisy
