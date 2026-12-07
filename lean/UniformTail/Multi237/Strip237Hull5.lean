module

public import UniformTail.Multi237.Strip237Hull5Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip237Hull5
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip237Hull5.txt"
private theorem count : cells.length = 7 := by decide +kernel
private def lookup (i : Fin 7) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 7) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 7 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(79/280), (17/60)⟩ ⟨(-13/1000), (125461/100000)⟩ (11171/100000) (23663/25000) (38227/100000) (32199/50000) (11171/100000) (223/3125) (2416554163896921489875450904535307710918343849/1843016727424788129506240178433695535937500000),
      ⟨(3298077/156250), (18521582554933289322326017/36868652280000000000000000), (18275000/87467481), (1179530705551864402883993714197565143/54539695683219214800000000000000000), (557654720798271699963218573743123976399/16470320240236536378000000000000000000)⟩⟩,
    slabs := [⟨⟨(-13/1000), (125461/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩, .leaf ⟨6, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(79/280), (17/60)⟩, ⟨(69820598821888108729/195220000000000000000), (4814639277/10000000000)⟩, (173583/156250), (145263/100000), (29869/10000)⟩,
   ⟨(50090283/100000000), (72536891/50000000), (281391/10000000)⟩, (3298077/156250), (29071/20000), (297673/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip237Hull5
#print axioms Sharp.UniformTail.Strip237Hull5.hull_noisy
