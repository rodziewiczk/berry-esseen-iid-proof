module

public import UniformTail.Multi278.Strip278Hull0Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip278Hull0
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip278Hull0.txt"
private theorem count : cells.length = 18 := by decide +kernel
private def lookup (i : Fin 18) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 18) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 18 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(139/420), (93/280)⟩ ⟨(-14967/10000), (5621/100000)⟩ (311/2500) (11681/12500) (9141/25000) (58549/100000) (311/2500) (1939/20000) (3307527551989/2800000000000),
      ⟨(84576391/5000000), (64877025994137281413233701/329687351910000000000000000), (32937500/144227923), (312996979477992113113712110809846600457/12939308443531843579500000000000000000), (953317400545463689891760404770768181/30712329747182511881250000000000000)⟩⟩,
    slabs := [⟨⟨(-14967/10000), (-443389/400000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩, .leaf ⟨7, by decide⟩, .leaf ⟨9, by decide⟩, .leaf ⟨11, by decide⟩, .leaf ⟨12, by decide⟩, .leaf ⟨13, by decide⟩, .leaf ⟨15, by decide⟩]⟩,
      ⟨⟨(-443389/400000), (-144049/200000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩, .leaf ⟨7, by decide⟩, .leaf ⟨9, by decide⟩, .leaf ⟨11, by decide⟩, .leaf ⟨12, by decide⟩, .leaf ⟨13, by decide⟩, .leaf ⟨16, by decide⟩]⟩,
      ⟨⟨(-144049/200000), (5621/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨6, by decide⟩, .leaf ⟨8, by decide⟩, .leaf ⟨10, by decide⟩, .leaf ⟨11, by decide⟩, .leaf ⟨12, by decide⟩, .leaf ⟨14, by decide⟩, .leaf ⟨17, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(139/420), (93/280)⟩, ⟨(1071859244714668009/3050312500000000000), (4892295639/10000000000)⟩, (4451389/5000000), (9109/6250), (6577/2500)⟩,
   ⟨(13898667/25000000), (126031551/100000000), (2866909/100000000)⟩, (84576391/5000000), (72883/50000), (262271/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip278Hull0
#print axioms Sharp.UniformTail.Strip278Hull0.hull_noisy
