module

public import UniformTail.Multi217.Strip217Hull5Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip217Hull5
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip217Hull5.txt"
private theorem count : cells.length = 8 := by decide +kernel
private def lookup (i : Fin 8) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 8) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 8 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(31/120), (109/420)⟩ ⟨(-83667/100000), (-107/5000)⟩ (14137/100000) (11697/12500) (40449/100000) (13899/20000) (14137/100000) (2011/25000) (11361/8000),
      ⟨(136971323/5000000), (1971274220000657299819103309/2761752161700000000000000000), (4237375000/21228098157), (321866216733438114540091368859175055279876896092757/16479321269007674271980372624037000000000000000000), (6412501983720665476055750520888794391762038575343/186809592463277378490876007165320000000000000000)⟩⟩,
    slabs := [⟨⟨(-83667/100000), (-107/5000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩, .leaf ⟨6, by decide⟩, .leaf ⟨7, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(31/120), (109/420)⟩, ⟨(19521102991018732441/48805000000000000000), (4449664531/10000000000)⟩, (7209017/5000000), (18539/12500), (322633/100000)⟩,
   ⟨(11589127973/26302401540), (108326923545/71194632496), (1863723/50000000)⟩, (136971323/5000000), (74177/50000), (160641/50000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip217Hull5
#print axioms Sharp.UniformTail.Strip217Hull5.hull_noisy
