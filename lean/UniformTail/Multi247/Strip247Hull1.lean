module

public import UniformTail.Multi247.Strip247Hull1Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip247Hull1
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip247Hull1.txt"
private theorem count : cells.length = 9 := by decide +kernel
private def lookup (i : Fin 9) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 9) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 9 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(247/840), (31/105)⟩ ⟨(-40369/50000), (-47/25000)⟩ (6709/50000) (93411/100000) (9739/25000) (12803/20000) (6709/50000) (571/6250) (2112887370002845817141248903340337438254906957017451303397067/1655631088693899895016862328196866993711713505274666250000000),
      ⟨(217382401/10000000), (107874352440406024256282119/261249382170000000000000000), (917600000/4265241309), (147167207883902212890387762506388177218818978246637/6606635608613523755146498914118500000000000000000), (780503299789272666123284076215686171240237527781/23855463616511152122596959849500000000000000000)⟩⟩,
    slabs := [⟨⟨(-40369/50000), (-47/25000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩, .leaf ⟨6, by decide⟩, .leaf ⟨7, by decide⟩, .leaf ⟨8, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(247/840), (31/105)⟩, ⟨(83402281756707328692867/228886400000000000000000), (9666763839/20000000000)⟩, (11441179/10000000), (147411/100000), (58219/20000)⟩,
   ⟨(4895650928/9144766935), (137724973/100000000), (328251/10000000)⟩, (217382401/10000000), (18423/12500), (7249/2500)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip247Hull1
#print axioms Sharp.UniformTail.Strip247Hull1.hull_noisy
