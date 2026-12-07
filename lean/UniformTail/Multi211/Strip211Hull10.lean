module

public import UniformTail.Multi211.Strip211Hull10Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip211Hull10
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip211Hull10.txt"
private theorem count : cells.length = 7 := by decide +kernel
private def lookup (i : Fin 7) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 7) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 7 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(211/840), (53/210)⟩ ⟨(-3517/100000), (77321/100000)⟩ (12337/100000) (94523/100000) (21401/50000) (68989/100000) (12337/100000) (6717/100000) (565712149419740160309500276392695089961686127665857303/399921442875354325673078361854483627841895650000000000),
      ⟨(270934547/10000000), (2151974273891895506419103309/2736585464130000000000000000), (83210000/426329253), (2666142952502362171153855745696557518945971/138672099014614495221244500000000000000000), (167884070477270394956231078021183364231913/4754220766806070148963062500000000000000)⟩⟩,
    slabs := [⟨⟨(-3517/100000), (77321/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩, .leaf ⟨6, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(211/840), (53/210)⟩, ⟨(711859244714668009/1952200000000000000), (1188112279/2500000000)⟩, (14259713/10000000), (153621/100000), (81641/25000)⟩,
   ⟨(22265319/50000000), (156809107/100000000), (33267/1000000)⟩, (270934547/10000000), (153739/100000), (325383/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip211Hull10
#print axioms Sharp.UniformTail.Strip211Hull10.hull_noisy
