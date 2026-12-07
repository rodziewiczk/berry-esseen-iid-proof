module

public import UniformTail.Multi208.Strip208Hull4Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip208Hull4
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip208Hull4.txt"
private theorem count : cells.length = 10 := by decide +kernel
private def lookup (i : Fin 10) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 10) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 10 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(26/105), (209/840)⟩ ⟨(-16871/20000), (-879/25000)⟩ (537/4000) (23503/25000) (5097/12500) (6897/10000) (537/4000) (1809/25000) (73068410486959020691246322692852963914856164252706404067607797/51232785875728413819330124147534913099001177677655825000000000),
      ⟨(57705793/2000000), (2245295398995014609719103309/2723636126610000000000000000), (433812500/2236506363), (97586258810911264417771665042923643998097481290773/5120518750208989900727898207358500000000000000000), (37097282132148201145192508104345163063779114708399/1049139850994338579553127627475500000000000000000)⟩⟩,
    slabs := [⟨⟨(-16871/20000), (-256581/400000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩, .leaf ⟨6, by decide⟩, .leaf ⟨7, by decide⟩]⟩,
      ⟨⟨(-256581/400000), (-87871/200000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩, .leaf ⟨6, by decide⟩, .leaf ⟨8, by decide⟩]⟩,
      ⟨⟨(-87871/200000), (-879/25000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩, .leaf ⟨6, by decide⟩, .leaf ⟨9, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(26/105), (209/840)⟩, ⟨(19521102991018732441/48805000000000000000), (441568529/1000000000)⟩, (3037147/2000000), (148807/100000), (164077/50000)⟩,
   ⟨(3769184337/8645055482), (156946187/100000000), (3642583/100000000)⟩, (57705793/2000000), (18601/12500), (327163/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip208Hull4
#print axioms Sharp.UniformTail.Strip208Hull4.hull_noisy
