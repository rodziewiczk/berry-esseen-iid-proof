module

public import UniformTail.Multi209.Strip209Hull3Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip209Hull3
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip209Hull3.txt"
private theorem count : cells.length = 5 := by decide +kernel
private def lookup (i : Fin 5) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 5) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 5 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(209/840), (1/4)⟩ ⟨(-16871/20000), (-879/25000)⟩ (5837/50000) (11841/12500) (973/2500) (33041/50000) (5837/50000) (3191/50000) (208138233981801386636990251721031953823017452081565053206361/146023937077648642921682174315098270633631179817402500000000),
      ⟨(273447639/10000000), (11714117862163888405392081/14433756730000000000000000), (625000/3227569), (175228724493178371506018609178117924760357415780883/8858676871365728147346886755353500000000000000000), (869914544356646955114735923275239186727673432187/24041132620669213501982550401375000000000000000)⟩⟩,
    slabs := [⟨⟨(-16871/20000), (-879/25000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(209/840), (1/4)⟩, ⟨(129721746608132740863/308288000000000000000), (4444136143/10000000000)⟩, (14391981/10000000), (144997/100000), (80439/25000)⟩,
   ⟨(4094493885/8805754933), (158436691/100000000), (317293/10000000)⟩, (273447639/10000000), (18123/12500), (80151/25000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip209Hull3
#print axioms Sharp.UniformTail.Strip209Hull3.hull_noisy
