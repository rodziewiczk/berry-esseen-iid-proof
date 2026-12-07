module

public import UniformTail.Multi230.Strip230Hull4Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip230Hull4
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip230Hull4.txt"
private theorem count : cells.length = 21 := by decide +kernel
private def lookup (i : Fin 21) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 21) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 21 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(23/84), (11/40)⟩ ⟨(-83399/100000), (-1961/100000)⟩ (13911/100000) (4671/5000) (7761/20000) (6723/10000) (13911/100000) (8597/100000) (19081447683819349637927803193897770069108545852981544361586519994979/14299296039357083147100203284027890493091619015529001033400000000000),
      ⟨(123831531/5000000), (25506944169478431516176243/44651427750000000000000000), (797500/3858319), (23832160065595138578500338806713150821819365025881668389/1152813953458388284189519251606666253500000000000000000), (4555328973548509338145963697941019180859308540319374509/136174764653626895018354827652561770500000000000000000)⟩⟩,
    slabs := [⟨⟨(-83399/100000), (-1067/2500)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩, .leaf ⟨6, by decide⟩, .leaf ⟨8, by decide⟩, .leaf ⟨11, by decide⟩, .leaf ⟨14, by decide⟩, .leaf ⟨15, by decide⟩, .leaf ⟨16, by decide⟩, .leaf ⟨17, by decide⟩, .leaf ⟨18, by decide⟩, .leaf ⟨19, by decide⟩]⟩,
      ⟨⟨(-1067/2500), (-44641/200000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩, .leaf ⟨7, by decide⟩, .leaf ⟨9, by decide⟩, .leaf ⟨12, by decide⟩, .leaf ⟨14, by decide⟩, .leaf ⟨15, by decide⟩, .leaf ⟨16, by decide⟩, .leaf ⟨17, by decide⟩, .leaf ⟨18, by decide⟩, .leaf ⟨20, by decide⟩]⟩,
      ⟨⟨(-44641/200000), (-1961/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩, .leaf ⟨7, by decide⟩, .leaf ⟨10, by decide⟩, .leaf ⟨13, by decide⟩, .leaf ⟨14, by decide⟩, .leaf ⟨15, by decide⟩, .leaf ⟨16, by decide⟩, .leaf ⟨17, by decide⟩, .leaf ⟨18, by decide⟩, .leaf ⟨20, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(23/84), (11/40)⟩, ⟨(7570696161468772625729/18177600000000000000000), (905775561/2000000000)⟩, (6517449/5000000), (72737/50000), (308237/100000)⟩,
   ⟨(4193571851/8888272286), (105155549971/72462044880), (141681/4000000)⟩, (123831531/5000000), (145579/100000), (307343/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip230Hull4
#print axioms Sharp.UniformTail.Strip230Hull4.hull_noisy
