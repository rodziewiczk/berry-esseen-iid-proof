module

public import UniformTail.Multi254.Strip254Hull1Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip254Hull1
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip254Hull1.txt"
private theorem count : cells.length = 5 := by decide +kernel
private def lookup (i : Fin 5) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 5) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 5 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(127/420), (17/56)⟩ ⟨(-40369/50000), (-47/25000)⟩ (13087/100000) (93483/100000) (9483/25000) (62473/100000) (13087/100000) (907/10000) (13913311918561448319160436019943562057250289278333/11106012939625908199803816254570330665064375000000),
      ⟨(201458729/10000000), (38223404850081050337744567/107286609920000000000000000), (517968750/2372697943), (17769620703401453119686106007312529064103/796358574944948678656000000000000000000), (6580822852383660975162913889646396013603/204398608535971770368000000000000000000)⟩⟩,
    slabs := [⟨⟨(-40369/50000), (-47/25000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(127/420), (17/56)⟩, ⟨(20547733671374782980027/53188400000000000000000), (9689869391/20000000000)⟩, (10603091/10000000), (145857/100000), (283537/100000)⟩,
   ⟨(5082609/10000000), (135091171/100000000), (1577593/50000000)⟩, (201458729/10000000), (145901/100000), (282763/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip254Hull1
#print axioms Sharp.UniformTail.Strip254Hull1.hull_noisy
