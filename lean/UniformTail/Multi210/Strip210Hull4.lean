module

public import UniformTail.Multi210.Strip210Hull4Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip210Hull4
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip210Hull4.txt"
private theorem count : cells.length = 5 := by decide +kernel
private def lookup (i : Fin 5) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 5) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 5 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(1/4), (211/840)⟩ ⟨(-16871/20000), (-879/25000)⟩ (537/4000) (23493/25000) (40739/100000) (34737/50000) (537/4000) (7423/100000) (139693/96000),
      ⟨(143126183/5000000), (2182861234247935207519103309/2732296424760000000000000000), (8294937500/42503400513), (745347336613956714783908668460113099190855204674992598361/38131055198992709961657057567575544366000000000000000000), (734790123061331354541684178666897891386541795876920825839879/20783108299911038252355663349369861599594000000000000000000)⟩⟩,
    slabs := [⟨⟨(-16871/20000), (-879/25000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(1/4), (211/840)⟩, ⟨(241729493761131127087/593550545796800000000), (441568529/1000000000)⟩, (7532957/5000000), (148807/100000), (164077/50000)⟩,
   ⟨(1998180099/4322527741), (5539057661/3532548232), (3620407/100000000)⟩, (143126183/5000000), (18601/12500), (163383/50000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip210Hull4
#print axioms Sharp.UniformTail.Strip210Hull4.hull_noisy
