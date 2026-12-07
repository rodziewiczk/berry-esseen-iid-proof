module

public import UniformTail.Multi222.Strip222Hull2Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip222Hull2
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip222Hull2.txt"
private theorem count : cells.length = 8 := by decide +kernel
private def lookup (i : Fin 8) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 8) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 8 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(37/140), (223/840)⟩ ⟨(-83399/100000), (-1961/100000)⟩ (1681/12500) (2932/3125) (10519/25000) (67677/100000) (1681/12500) (1977/25000) (671064954070676859638912210760714414720667347479406273963297/490885504554191383938539317905148354606174989560600000000000),
      ⟨(51873477/2000000), (166067552613223526756282119/252908596710000000000000000), (8599437500/42555361779), (223129774797359719972063326320521979366443177073/11031379578521469497796485365500000000000000000), (3985467536142663049334975249530175680312355313209/115852911608811649818559385352750000000000000000)⟩⟩,
    slabs := [⟨⟨(-83399/100000), (-1961/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩, .leaf ⟨6, by decide⟩, .leaf ⟨7, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(37/140), (223/840)⟩, ⟨(72694968610474829089/195220000000000000000), (4767213923/10000000000)⟩, (2730183/2000000), (152329/100000), (39313/12500)⟩,
   ⟨(2176487537/4486132475), (149642111/100000000), (3502581/100000000)⟩, (51873477/2000000), (15239/10000), (313949/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip222Hull2
#print axioms Sharp.UniformTail.Strip222Hull2.hull_noisy
