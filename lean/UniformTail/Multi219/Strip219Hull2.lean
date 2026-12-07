module

public import UniformTail.Multi219.Strip219Hull2Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip219Hull2
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip219Hull2.txt"
private theorem count : cells.length = 19 := by decide +kernel
private def lookup (i : Fin 19) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 19) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 19 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(73/280), (11/42)⟩ ⟨(-83667/100000), (-107/5000)⟩ (3421/25000) (93733/100000) (42943/100000) (8627/12500) (3421/25000) (4031/50000) (132971/96000),
      ⟨(1690069/62500), (1912801519463577897619103309/2769927797070000000000000000), (8525000000/42516056331), (248967662486965271948630064350780463104387594197/12205174950852918318258989899500000000000000000), (371627514951959719252804841373283555183724644697/10732660650987400439045438812875000000000000000)⟩⟩,
    slabs := [⟨⟨(-83667/100000), (-85807/200000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨7, by decide⟩, .leaf ⟨8, by decide⟩, .leaf ⟨9, by decide⟩, .leaf ⟨11, by decide⟩, .leaf ⟨14, by decide⟩, .leaf ⟨16, by decide⟩, .leaf ⟨17, by decide⟩, .leaf ⟨18, by decide⟩]⟩,
      ⟨⟨(-85807/200000), (-90087/400000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨5, by decide⟩, .leaf ⟨7, by decide⟩, .leaf ⟨8, by decide⟩, .leaf ⟨10, by decide⟩, .leaf ⟨12, by decide⟩, .leaf ⟨15, by decide⟩, .leaf ⟨16, by decide⟩, .leaf ⟨17, by decide⟩, .leaf ⟨18, by decide⟩]⟩,
      ⟨⟨(-90087/400000), (-107/5000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨6, by decide⟩, .leaf ⟨7, by decide⟩, .leaf ⟨8, by decide⟩, .leaf ⟨10, by decide⟩, .leaf ⟨13, by decide⟩, .leaf ⟨15, by decide⟩, .leaf ⟨16, by decide⟩, .leaf ⟨17, by decide⟩, .leaf ⟨18, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(73/280), (11/42)⟩, ⟨(711859244714668009/1952200000000000000), (4767213923/10000000000)⟩, (88951/62500), (30821/20000), (79977/25000)⟩,
   ⟨(18118161811/35325482320), (75408009/50000000), (3591709/100000000)⟩, (1690069/62500), (77061/50000), (318957/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip219Hull2
#print axioms Sharp.UniformTail.Strip219Hull2.hull_noisy
