module

public import UniformTail.Multi229.Strip229Hull4Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip229Hull4
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip229Hull4.txt"
private theorem count : cells.length = 13 := by decide +kernel
private def lookup (i : Fin 13) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 13) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 13 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(229/840), (23/84)⟩ ⟨(-83399/100000), (-1961/100000)⟩ (6879/50000) (46759/50000) (19309/50000) (16807/25000) (6879/50000) (8449/100000) (12961/9600),
      ⟨(1554219/62500), (1633642897478180886619103309/2809248120630000000000000000), (8768750000/42550497549), (100976544657332301577316505249714647913338705714098073580771829/4878258520368954811061491181927526904144456500000000000000000), (10862011946052518201494538762044822248350158030186473453029603/322264254991171175422378740388357442651900250000000000000000)⟩⟩,
    slabs := [⟨⟨(-83399/100000), (-1067/2500)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩, .leaf ⟨6, by decide⟩, .leaf ⟨8, by decide⟩, .leaf ⟨10, by decide⟩, .leaf ⟨11, by decide⟩, .leaf ⟨12, by decide⟩]⟩,
      ⟨⟨(-1067/2500), (-1961/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩, .leaf ⟨7, by decide⟩, .leaf ⟨9, by decide⟩, .leaf ⟨10, by decide⟩, .leaf ⟨11, by decide⟩, .leaf ⟨12, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(229/840), (23/84)⟩, ⟨(279587535546975152596029/676561358652160000000000), (9039240703/20000000000)⟩, (81801/62500), (145033/100000), (154479/50000)⟩,
   ⟨(4193571851/8888272286), (106039675737/72313925624), (3513611/100000000)⟩, (1554219/62500), (145121/100000), (15403/5000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip229Hull4
#print axioms Sharp.UniformTail.Strip229Hull4.hull_noisy
