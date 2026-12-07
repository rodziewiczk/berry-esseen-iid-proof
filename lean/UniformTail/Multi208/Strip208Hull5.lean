module

public import UniformTail.Multi208.Strip208Hull5Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip208Hull5
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip208Hull5.txt"
private theorem count : cells.length = 16 := by decide +kernel
private def lookup (i : Fin 16) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 16) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 16 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(26/105), (209/840)⟩ ⟨(-3517/100000), (27823/20000)⟩ (1497/12500) (592/625) (5353/12500) (2789/4000) (1497/12500) (3213/50000) (71421719362683465806056677003836905329425379094821733/49985230640678492633821761899113247715259050000000000),
      ⟨(137490327/5000000), (2245295398995014609719103309/2723636126610000000000000000), (8242437500/42661285569), (333234870937856617558811745994088318101727/17453130321777392306368500000000000000000), (675344406357547155390158356976051175987877/18978593027199161988670500000000000000000)⟩⟩,
    slabs := [⟨⟨(-3517/100000), (67799/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩, .leaf ⟨7, by decide⟩, .leaf ⟨9, by decide⟩, .leaf ⟨11, by decide⟩, .leaf ⟨14, by decide⟩, .leaf ⟨15, by decide⟩]⟩,
      ⟨⟨(67799/100000), (103457/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨6, by decide⟩, .leaf ⟨8, by decide⟩, .leaf ⟨10, by decide⟩, .leaf ⟨12, by decide⟩, .leaf ⟨14, by decide⟩, .leaf ⟨15, by decide⟩]⟩,
      ⟨⟨(103457/100000), (27823/20000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨6, by decide⟩, .leaf ⟨8, by decide⟩, .leaf ⟨10, by decide⟩, .leaf ⟨13, by decide⟩, .leaf ⟨14, by decide⟩, .leaf ⟨15, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(26/105), (209/840)⟩, ⟨(711859244714668009/1952200000000000000), (1188112279/2500000000)⟩, (7236333/5000000), (76881/50000), (82733/25000)⟩,
   ⟨(22197017/50000000), (158868011/100000000), (3262391/100000000)⟩, (137490327/5000000), (153759/100000), (13181/4000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip208Hull5
#print axioms Sharp.UniformTail.Strip208Hull5.hull_noisy
