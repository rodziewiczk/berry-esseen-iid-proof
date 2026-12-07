module

public import UniformTail.Multi254.Strip254Hull0Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip254Hull0
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip254Hull0.txt"
private theorem count : cells.length = 3 := by decide +kernel
private def lookup (i : Fin 3) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 3) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 3 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(127/420), (17/56)⟩ ⟨(-77617/50000), (-80737/100000)⟩ (4579/50000) (47687/50000) (8769/25000) (60219/100000) (4579/50000) (647/10000) (35242378695801734790897084885070776818287254683387/28090545389604645893548613957805913576132500000000),
      ⟨(8410103/500000), (38223404850081050337744567/107286609920000000000000000), (345312500/1596928277), (280931135443147768175475265399915252948293/11836706256219877494784000000000000000000), (21305951811952655415220820932447704843/634260286883800514560000000000000000)⟩⟩,
    slabs := [⟨⟨(-77617/50000), (-80737/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(127/420), (17/56)⟩, ⟨(69820598821888108729/195220000000000000000), (9689869391/20000000000)⟩, (442637/500000), (17551/12500), (140087/50000)⟩,
   ⟨(55140337/100000000), (139807451/100000000), (2228881/100000000)⟩, (8410103/500000), (140457/100000), (55853/20000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip254Hull0
#print axioms Sharp.UniformTail.Strip254Hull0.hull_noisy
