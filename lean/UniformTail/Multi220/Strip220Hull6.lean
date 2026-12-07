module

public import UniformTail.Multi220.Strip220Hull6Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip220Hull6
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip220Hull6.txt"
private theorem count : cells.length = 5 := by decide +kernel
private def lookup (i : Fin 5) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 5) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 5 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(11/42), (221/840)⟩ ⟨(-83667/100000), (-107/5000)⟩ (171/1250) (93723/100000) (1947/5000) (34363/50000) (171/1250) (4001/50000) (11361/8000),
      ⟨(267310107/10000000), (1883895291212538196519103309/2773976162580000000000000000), (125734375/625308894), (25565517966673060817523871722129215074364584612487/1257784979017578920310127025391000000000000000000), (1108664666044188763576976002891769110442243817700259/31907585982234628106082804303687000000000000000000)⟩⟩,
    slabs := [⟨⟨(-83667/100000), (-107/5000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(11/42), (221/840)⟩, ⟨(284955195659619428909301/697648583605760000000000), (4449664531/10000000000)⟩, (14068953/10000000), (18159/12500), (63747/20000)⟩,
   ⟨(6184066225/13209410298), (109365325753/71194632496), (447561/12500000)⟩, (267310107/10000000), (36311/25000), (397/125)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip220Hull6
#print axioms Sharp.UniformTail.Strip220Hull6.hull_noisy
