module

public import UniformTail.Multi249.Strip249Hull1Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip249Hull1
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip249Hull1.txt"
private theorem count : cells.length = 6 := by decide +kernel
private def lookup (i : Fin 6) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 6) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 6 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(83/280), (25/84)⟩ ⟨(-40369/50000), (-47/25000)⟩ (418/3125) (23349/25000) (1937/5000) (7959/12500) (418/3125) (2303/25000) (2264379343184613850448194325096882650484931999761418258911767/1783266220219331183452878861287496098168266162171704000000000),
      ⟨(10720237/500000), (103759096091580624056282119/261857241450000000000000000), (1843750000/8532653661), (74302759175805465977203285886979004090344423423821/3306058262568473149505276160135750000000000000000), (12093371403975879079862606885622355607172348773/370557221763528933475825217700000000000000000)⟩⟩,
    slabs := [⟨⟨(-40369/50000), (-47/25000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(83/280), (25/84)⟩, ⟨(83402281756707328692867/228886400000000000000000), (9666763839/20000000000)⟩, (564223/500000), (29427/20000), (57807/20000)⟩,
   ⟨(2499735867/4616660779), (13687739/10000000), (651579/20000000)⟩, (10720237/500000), (147107/100000), (144037/50000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip249Hull1
#print axioms Sharp.UniformTail.Strip249Hull1.hull_noisy
