module

public import UniformTail.Multi246.Strip246Hull4Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip246Hull4
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip246Hull4.txt"
private theorem count : cells.length = 5 := by decide +kernel
private def lookup (i : Fin 5) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 5) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 5 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(41/140), (247/840)⟩ ⟨(-189/100000), (24241/20000)⟩ (2143/20000) (23683/25000) (18403/50000) (31233/50000) (2143/20000) (7207/100000) (5799988386737009003246527411904769678005238625639/4531052706879818915169146981751271278180000000000),
      ⟨(193213603/10000000), (1209581908780505967919103309/2870364741930000000000000000), (2288609375/10733425353), (75517545114663648586152449695854521303/3353743347724609681380000000000000000), (899230322154813510688452568338723598061059/26862499453643240065974750000000000000000)⟩⟩,
    slabs := [⟨⟨(-189/100000), (24241/20000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(41/140), (247/840)⟩, ⟨(69820598821888108729/195220000000000000000), (9642064131/20000000000)⟩, (10169137/10000000), (143161/100000), (289283/100000)⟩,
   ⟨(1301899/2500000), (70730827/50000000), (661167/25000000)⟩, (193213603/10000000), (143129/100000), (1801/625)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip246Hull4
#print axioms Sharp.UniformTail.Strip246Hull4.hull_noisy
