module

public import UniformTail.Multi233.Strip233Hull4Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip233Hull4
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip233Hull4.txt"
private theorem count : cells.length = 9 := by decide +kernel
private def lookup (i : Fin 9) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 9) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 9 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(233/840), (39/140)⟩ ⟨(-16571/20000), (-1599/100000)⟩ (13577/100000) (93517/100000) (18697/50000) (66431/100000) (13577/100000) (427/5000) (6474841436764305072696028252012600780503981102898653152273997481650877/4892667622021149272404411097224109069890895143492365251552040000000000),
      ⟨(60010569/2500000), (169793525149335786913233701/313807265730000000000000000), (49237500/236588219), (13590743394503192423345586381178080749696930954145459032089/646018047795153745531384860787798474120750000000000000000), (22430347808809213230140328815397335862015215033091324320633/670660627974559868886749615845086111240750000000000000000)⟩⟩,
    slabs := [⟨⟨(-16571/20000), (-1599/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩, .leaf ⟨6, by decide⟩, .leaf ⟨7, by decide⟩, .leaf ⟨8, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(233/840), (39/140)⟩, ⟨(7570696161468772625729/18177600000000000000000), (905775561/2000000000)⟩, (3158451/2500000), (142777/100000), (61033/20000)⟩,
   ⟨(4193571851/8888272286), (105155549971/72462044880), (171669/5000000)⟩, (60010569/2500000), (142771/100000), (151879/50000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip233Hull4
#print axioms Sharp.UniformTail.Strip233Hull4.hull_noisy
