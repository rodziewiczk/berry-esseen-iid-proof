module

public import UniformTail.Multi263.Strip263Hull1Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip263Hull1
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip263Hull1.txt"
private theorem count : cells.length = 9 := by decide +kernel
private def lookup (i : Fin 9) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 9) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 9 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(263/840), (11/35)⟩ ⟨(-77303/100000), (1051/50000)⟩ (13649/100000) (93061/100000) (37727/100000) (15363/25000) (13649/100000) (247/2500) (428973846041/350000000000),
      ⟨(194693171/10000000), (94347158754203449913233701/324961536200000000000000000), (1056000000/4741944473), (340926635424263720888330691720390715098669/14974797429795414626282000000000000000000), (1340003345506867129373234431970894885397/42604738096116819994000000000000000000)⟩⟩,
    slabs := [⟨⟨(-77303/100000), (1051/50000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩, .leaf ⟨6, by decide⟩, .leaf ⟨7, by decide⟩, .leaf ⟨8, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(263/840), (11/35)⟩, ⟨(1071859244714668009/3050312500000000000), (9705132011/20000000000)⟩, (10247009/10000000), (3657/2500), (55283/20000)⟩,
   ⟨(25849013/50000000), (130590399/100000000), (3225623/100000000)⟩, (194693171/10000000), (146293/100000), (34441/12500)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip263Hull1
#print axioms Sharp.UniformTail.Strip263Hull1.hull_noisy
