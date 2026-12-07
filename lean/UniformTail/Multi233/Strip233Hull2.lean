module

public import UniformTail.Multi233.Strip233Hull2Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip233Hull2
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip233Hull2.txt"
private theorem count : cells.length = 12 := by decide +kernel
private def lookup (i : Fin 12) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 12) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 12 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(233/840), (39/140)⟩ ⟨(-16571/20000), (-1599/100000)⟩ (13479/100000) (93603/100000) (40673/100000) (66473/100000) (13479/100000) (343/4000) (12961/9600),
      ⟨(12079307/500000), (169793525149335786913233701/313807265730000000000000000), (32825000/157764271), (208954719288857088286800124111109692394377081566877/9753952641849504353061027115615500000000000000000), (725414952575488591779854125261016202725180960863/21541931126782825843112188767140625000000000000)⟩⟩,
    slabs := [⟨⟨(-16571/20000), (-42227/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨6, by decide⟩, .leaf ⟨8, by decide⟩, .leaf ⟨9, by decide⟩, .leaf ⟨10, by decide⟩, .leaf ⟨11, by decide⟩]⟩,
      ⟨⟨(-42227/100000), (-1599/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨5, by decide⟩, .leaf ⟨7, by decide⟩, .leaf ⟨8, by decide⟩, .leaf ⟨9, by decide⟩, .leaf ⟨10, by decide⟩, .leaf ⟨11, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(233/840), (39/140)⟩, ⟨(69820598821888108729/195220000000000000000), (4793612291/10000000000)⟩, (635753/500000), (3749/2500), (305119/100000)⟩,
   ⟨(5839976775/11038291216), (144116831/100000000), (340963/10000000)⟩, (12079307/500000), (74989/50000), (18993/6250)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip233Hull2
#print axioms Sharp.UniformTail.Strip233Hull2.hull_noisy
