module

public import UniformTail.Multi233.Strip233Hull3Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip233Hull3
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip233Hull3.txt"
private theorem count : cells.length = 5 := by decide +kernel
private def lookup (i : Fin 5) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 5) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 5 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(233/840), (39/140)⟩ ⟨(-16571/20000), (-1599/100000)⟩ (3191/25000) (1879/2000) (19943/50000) (32753/50000) (3191/25000) (4009/50000) (1519356269586521233218019969942518908616685730070251234732671/1146436153123344329921488469020675202368875991408170000000000),
      ⟨(233646287/10000000), (169793525149335786913233701/313807265730000000000000000), (246187500/1185377081), (12738179479148270332460982989118613359654177682313/598307575663707189945472946281500000000000000000), (556939986347734983577175432728853794166542793899/16432297501602260471088697142250000000000000000)⟩⟩,
    slabs := [⟨⟨(-16571/20000), (-1599/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(233/840), (39/140)⟩, ⟨(86075734316437531965363/223508800000000000000000), (9487800821/20000000000)⟩, (12297173/10000000), (74167/50000), (302387/100000)⟩,
   ⟨(4623481639/9057755610), (145010149/100000000), (808631/25000000)⟩, (233646287/10000000), (74193/50000), (302041/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip233Hull3
#print axioms Sharp.UniformTail.Strip233Hull3.hull_noisy
