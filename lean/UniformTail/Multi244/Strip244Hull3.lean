module

public import UniformTail.Multi244.Strip244Hull3Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip244Hull3
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip244Hull3.txt"
private theorem count : cells.length = 5 := by decide +kernel
private def lookup (i : Fin 5) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 5) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 5 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(61/210), (7/24)⟩ ⟨(-40833/50000), (-403/50000)⟩ (12533/100000) (46939/50000) (38441/100000) (63631/100000) (12533/100000) (4187/50000) (209120619392433848960725633136797904223018496852659789597149/162555723665374258134304464371391081627745940406960000000000),
      ⟨(53476469/2500000), (179452888098226481445586187/409076704350000000000000000), (5312500/24918687), (677315515272392742226268601547462840115608085029/30497463521619617900736315470250000000000000000), (57572445440492747272947902104467285846852403367/1732052501939747057410845634950000000000000000)⟩⟩,
    slabs := [⟨⟨(-40833/50000), (-403/50000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(61/210), (7/24)⟩, ⟨(28490902766075948728841/72710400000000000000000), (2389220807/5000000000)⟩, (2814551/2500000), (146009/100000), (291707/100000)⟩,
   ⟨(38894861261/73477028848), (140136111/100000000), (618799/20000000)⟩, (53476469/2500000), (36541/25000), (291219/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip244Hull3
#print axioms Sharp.UniformTail.Strip244Hull3.hull_noisy
