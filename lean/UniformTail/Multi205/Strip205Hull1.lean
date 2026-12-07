module

public import UniformTail.Multi205.Strip205Hull1Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip205Hull1
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip205Hull1.txt"
private theorem count : cells.length = 10 := by decide +kernel
private def lookup (i : Fin 10) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 10) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 10 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(41/168), (103/420)⟩ ⟨(-16871/20000), (-879/25000)⟩ (13269/100000) (23539/25000) (21169/50000) (68259/100000) (13269/100000) (871/12500) (3892673257657599398740083003920822371833572385314440213250584681/2702372835734788224067950475226452467022239568584699600000000000),
      ⟨(73512349/2500000), (2340597256203133713019103309/2710438157070000000000000000), (4081375000/21248315361), (321711051873189074293803628003149103216933281974369/17098367799487798632801566418342750000000000000000), (2305282733409568026324845275974937650354270614819/64334874462662126538834981045075000000000000000)⟩⟩,
    slabs := [⟨⟨(-16871/20000), (-256581/400000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩, .leaf ⟨6, by decide⟩, .leaf ⟨7, by decide⟩]⟩,
      ⟨⟨(-256581/400000), (-87871/200000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩, .leaf ⟨6, by decide⟩, .leaf ⟨8, by decide⟩]⟩,
      ⟨⟨(-87871/200000), (-879/25000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩, .leaf ⟨6, by decide⟩, .leaf ⟨9, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(41/168), (103/420)⟩, ⟨(711859244714668009/1952200000000000000), (9487800821/20000000000)⟩, (3869071/2500000), (9519/6250), (164477/50000)⟩,
   ⟨(3769184337/8645055482), (39714533/25000000), (1817879/50000000)⟩, (73512349/2500000), (152287/100000), (327959/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip205Hull1
#print axioms Sharp.UniformTail.Strip205Hull1.hull_noisy
