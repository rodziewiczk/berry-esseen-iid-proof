module

public import UniformTail.Multi247.Strip247Hull4Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip247Hull4
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip247Hull4.txt"
private theorem count : cells.length = 5 := by decide +kernel
private def lookup (i : Fin 5) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 5) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 5 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(247/840), (31/105)⟩ ⟨(-189/100000), (120719/100000)⟩ (10669/100000) (47369/50000) (3669/10000) (31129/50000) (10669/100000) (7213/100000) (4431155638767070763564659648820547028439607452039729/3470727706236521769191680494230665047477495000000000),
      ⟨(95688959/5000000), (107874352440406024256282119/261249382170000000000000000), (9176000000/42941189151), (231381851134853564639991176483560252308133/10229909870951442002840250000000000000000), (30590462164163950573770115414953345474341/914306965638041344566750000000000000000)⟩⟩,
    slabs := [⟨⟨(-189/100000), (120719/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(247/840), (31/105)⟩, ⟨(69820598821888108729/195220000000000000000), (9666763839/20000000000)⟩, (5036261/5000000), (5717/4000), (287933/100000)⟩,
   ⟨(5229031/10000000), (35265987/25000000), (2627689/100000000)⟩, (95688959/5000000), (7149/5000), (143569/50000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip247Hull4
#print axioms Sharp.UniformTail.Strip247Hull4.hull_noisy
