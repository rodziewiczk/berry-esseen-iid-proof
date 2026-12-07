module

public import UniformTail.Multi221.Strip221Hull2Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip221Hull2
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip221Hull2.txt"
private theorem count : cells.length = 18 := by decide +kernel
private def lookup (i : Fin 18) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 18) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 18 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(221/840), (37/140)⟩ ⟨(-83667/100000), (-107/5000)⟩ (13679/100000) (46853/50000) (21287/50000) (68623/100000) (13679/100000) (4069/50000) (132971/96000),
      ⟨(133006061/5000000), (206134349367388721713233701/308666486730000000000000000), (238187500/1181261669), (136704346116889913591435511953729740119997466500219/6665826960255838531491998313964250000000000000000), (1591158071273687364493306337077992949398773003347/46155174488623587508574575353875000000000000000)⟩⟩,
    slabs := [⟨⟨(-83667/100000), (-85807/200000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩, .leaf ⟨6, by decide⟩, .leaf ⟨7, by decide⟩, .leaf ⟨8, by decide⟩, .leaf ⟨10, by decide⟩, .leaf ⟨12, by decide⟩, .leaf ⟨14, by decide⟩, .leaf ⟨15, by decide⟩, .leaf ⟨16, by decide⟩, .leaf ⟨17, by decide⟩]⟩,
      ⟨⟨(-85807/200000), (-107/5000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩, .leaf ⟨6, by decide⟩, .leaf ⟨7, by decide⟩, .leaf ⟨9, by decide⟩, .leaf ⟨11, by decide⟩, .leaf ⟨13, by decide⟩, .leaf ⟨14, by decide⟩, .leaf ⟨15, by decide⟩, .leaf ⟨16, by decide⟩, .leaf ⟨17, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(221/840), (37/140)⟩, ⟨(55044655165024084567/140013682588400000000), (2288990907/5000000000)⟩, (7000319/5000000), (76743/50000), (397/125)⟩,
   ⟨(18118161811/35325482320), (585177/390625), (892619/25000000)⟩, (133006061/5000000), (153401/100000), (15833/5000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip221Hull2
#print axioms Sharp.UniformTail.Strip221Hull2.hull_noisy
