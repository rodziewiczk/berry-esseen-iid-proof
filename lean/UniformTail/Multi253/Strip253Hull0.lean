module

public import UniformTail.Multi253.Strip253Hull0Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip253Hull0
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip253Hull0.txt"
private theorem count : cells.length = 3 := by decide +kernel
private def lookup (i : Fin 3) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 3) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 3 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(253/840), (127/420)⟩ ⟨(-19493/12500), (-80737/100000)⟩ (1853/20000) (19067/20000) (7051/20000) (30241/50000) (1853/20000) (6509/100000) (31830130267000866684347921356644063777418986789126303/25307030233534624364880089884494644186375600000000000),
      ⟨(170514151/10000000), (1053455393473228060219103309/2893522939650000000000000000), (116284375/538795719), (506190043811866836442367796495964082884087/21441520432195542152470500000000000000000), (269817201044772081505324989743697934566127/8029605369445691606074500000000000000000)⟩⟩,
    slabs := [⟨⟨(-19493/12500), (-80737/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(253/840), (127/420)⟩, ⟨(69820598821888108729/195220000000000000000), (9666763839/20000000000)⟩, (8974429/10000000), (17581/12500), (281269/100000)⟩,
   ⟨(54852437/100000000), (140112659/100000000), (28241/1250000)⟩, (170514151/10000000), (140719/100000), (140177/50000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip253Hull0
#print axioms Sharp.UniformTail.Strip253Hull0.hull_noisy
