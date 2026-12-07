module

public import UniformTail.Multi226.Strip226Hull1Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip226Hull1
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip226Hull1.txt"
private theorem count : cells.length = 4 := by decide +kernel
private def lookup (i : Fin 4) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 4) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 4 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(113/420), (227/840)⟩ ⟨(-83399/100000), (-1961/100000)⟩ (4911/50000) (11917/12500) (3669/10000) (15649/25000) (4911/50000) (5989/100000) (1769133747820510738380076792273492866821311067508215100860939/1305233525868331080266055542403654934464018177398275000000000),
      ⟨(22231121/1000000), (1715079629951299989919103309/2797721171280000000000000000), (2174234375/10743399009), (282160082480271517468684289823569020421599/12938121852558127878492000000000000000000), (5267960388613780076335638519621981645000899/147277867681749687234156000000000000000000)⟩⟩,
    slabs := [⟨⟨(-83399/100000), (-1961/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(113/420), (227/840)⟩, ⟨(279891758397321890321/727104000000000000000), (2389220807/5000000000)⟩, (1170059/1000000), (141233/100000), (3767/1250)⟩,
   ⟨(194154109/370068938), (151837493/100000000), (638551/25000000)⟩, (22231121/1000000), (70681/50000), (3767/1250)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip226Hull1
#print axioms Sharp.UniformTail.Strip226Hull1.hull_noisy
