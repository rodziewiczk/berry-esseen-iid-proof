module

public import UniformTail.Multi228.Strip228Hull3Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip228Hull3
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip228Hull3.txt"
private theorem count : cells.length = 4 := by decide +kernel
private def lookup (i : Fin 4) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 4) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 4 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(19/70), (229/840)⟩ ⟨(-83399/100000), (-1961/100000)⟩ (11783/100000) (1181/1250) (19759/50000) (8167/12500) (11783/100000) (7173/100000) (242306838478267200693759796099920409124483475267969786313301/180154306753087574794066636637950432509315925161900000000000),
      ⟨(58408299/2500000), (150960763056747326156282119/255039192450000000000000000), (2186234375/10690684956), (200171451947875083104518485153278258343684361291/9517834246882640961227811988500000000000000000), (816895380714040789422030238206543824598631704493/23647148883973016800641784369500000000000000000)⟩⟩,
    slabs := [⟨⟨(-83399/100000), (-1961/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(19/70), (229/840)⟩, ⟨(1850333350915849485027/4763300263040000000000), (9487800821/20000000000)⟩, (3074121/2500000), (73677/50000), (305679/100000)⟩,
   ⟨(2262301796/4528877805), (148625139/100000000), (189521/6250000)⟩, (58408299/2500000), (147409/100000), (305327/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip228Hull3
#print axioms Sharp.UniformTail.Strip228Hull3.hull_noisy
