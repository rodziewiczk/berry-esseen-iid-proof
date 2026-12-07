module

public import UniformTail.Multi208.Strip208Hull3Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip208Hull3
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip208Hull3.txt"
private theorem count : cells.length = 10 := by decide +kernel
private def lookup (i : Fin 10) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 10) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 10 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(26/105), (209/840)⟩ ⟨(-16871/20000), (-879/25000)⟩ (2659/20000) (94071/100000) (10497/25000) (13789/20000) (2659/20000) (7217/100000) (1218640631201666974821127716440468889393691497243346972629410317/853830433616440337177557133173576385082462767362972200000000000),
      ⟨(288897831/10000000), (2245295398995014609719103309/2723636126610000000000000000), (4121218750/21254322663), (29041851483552392421005344665767904254505536304863/1505412676169911789497660818672250000000000000000), (1640318284970578072589557050866165117630814449114069/46153321754401347873587195167441500000000000000000)⟩⟩,
    slabs := [⟨⟨(-16871/20000), (-256581/400000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩, .leaf ⟨6, by decide⟩, .leaf ⟨7, by decide⟩]⟩,
      ⟨⟨(-256581/400000), (-87871/200000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩, .leaf ⟨6, by decide⟩, .leaf ⟨8, by decide⟩]⟩,
      ⟨⟨(-87871/200000), (-879/25000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩, .leaf ⟨6, by decide⟩, .leaf ⟨9, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(26/105), (209/840)⟩, ⟨(241729493761131127087/593550545796800000000), (4444136143/10000000000)⟩, (15205149/10000000), (75749/50000), (164077/50000)⟩,
   ⟨(1985666846/4322527741), (157108827/100000000), (1804257/50000000)⟩, (288897831/10000000), (30317/20000), (327163/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip208Hull3
#print axioms Sharp.UniformTail.Strip208Hull3.hull_noisy
