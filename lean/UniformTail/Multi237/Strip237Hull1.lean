module

public import UniformTail.Multi237.Strip237Hull1Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip237Hull1
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip237Hull1.txt"
private theorem count : cells.length = 4 := by decide +kernel
private def lookup (i : Fin 4) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 4) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 4 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(79/280), (17/60)⟩ ⟨(-16481/20000), (-1299/100000)⟩ (2853/25000) (47231/50000) (36947/100000) (62683/100000) (2853/25000) (7373/100000) (39508573917601394182097901177579894210783096480728427703523/30119228161702452881004835079617176204322617930150000000000),
      ⟨(108156493/5000000), (18521582554933289322326017/36868652280000000000000000), (182750000/874143279), (22310539379038853985929507466383093484683420689/1007627635768290476839031142000000000000000000), (55546232466369960587870974101913698103431780389/1620685856612183946996520854000000000000000000)⟩⟩,
    slabs := [⟨⟨(-16481/20000), (-1299/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(79/280), (17/60)⟩, ⟨(208638687300923246667/531884000000000000000), (4814639277/10000000000)⟩, (5692447/5000000), (71239/50000), (147081/50000)⟩,
   ⟨(960488938/1828953387), (144614103/100000000), (2872969/100000000)⟩, (108156493/5000000), (142511/100000), (36729/12500)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip237Hull1
#print axioms Sharp.UniformTail.Strip237Hull1.hull_noisy
