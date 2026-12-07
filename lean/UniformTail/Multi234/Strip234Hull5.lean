module

public import UniformTail.Multi234.Strip234Hull5Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip234Hull5
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip234Hull5.txt"
private theorem count : cells.length = 3 := by decide +kernel
private def lookup (i : Fin 3) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 3) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 3 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(39/140), (47/168)⟩ ⟨(-16481/20000), (-1299/100000)⟩ (13609/100000) (93541/100000) (40589/100000) (3317/5000) (13609/100000) (8639/100000) (11361/8000),
      ⟨(239540391/10000000), (1502316636922982381119103309/2827957522950000000000000000), (201953125/967868433), (14973142259074232115811437007977435823913/704552596885112104909500000000000000000), (241367750485453624479373961360833954999/7209521758702810106175000000000000000)⟩⟩,
    slabs := [⟨⟨(-16481/20000), (-1299/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(39/140), (47/168)⟩, ⟨(711859244714668009/1952200000000000000), (9560506209/20000000000)⟩, (12607389/10000000), (74933/50000), (304127/100000)⟩,
   ⟨(3231883847/6284350051), (143516117/100000000), (858157/25000000)⟩, (239540391/10000000), (1873/1250), (302903/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip234Hull5
#print axioms Sharp.UniformTail.Strip234Hull5.hull_noisy
