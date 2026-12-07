module

public import UniformTail.Multi223.Strip223Hull2Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip223Hull2
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip223Hull2.txt"
private theorem count : cells.length = 8 := by decide +kernel
private def lookup (i : Fin 8) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 8) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 8 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(223/840), (4/15)⟩ ⟨(-83399/100000), (-1961/100000)⟩ (84/625) (93781/100000) (21051/50000) (13619/20000) (84/625) (8091/100000) (132971/96000),
      ⟨(260007761/10000000), (256928156361345584745586187/397994974920000000000000000), (176000000/868583061), (1759719027713999116632963470812797699414479982552323/84973397195450775748187763311298000000000000000000), (38681175833416508277411655958039100664836639803/1124467352466097181262094280400000000000000000)⟩⟩,
    slabs := [⟨⟨(-83399/100000), (-1961/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩, .leaf ⟨6, by decide⟩, .leaf ⟨7, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(223/840), (4/15)⟩, ⟨(711859244714668009/1952200000000000000), (4767213923/10000000000)⟩, (13684619/10000000), (7619/5000), (3153/1000)⟩,
   ⟨(73602071879/142389264992), (149077539/100000000), (3490771/100000000)⟩, (260007761/10000000), (30501/20000), (62837/20000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip223Hull2
#print axioms Sharp.UniformTail.Strip223Hull2.hull_noisy
