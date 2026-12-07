module

public import UniformTail.Multi260.Strip260Hull1Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip260Hull1
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip260Hull1.txt"
private theorem count : cells.length = 10 := by decide +kernel
private def lookup (i : Fin 10) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 10) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 10 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(13/42), (87/280)⟩ ⟨(-19383/25000), (39/2000)⟩ (13843/100000) (4651/5000) (9521/25000) (62091/100000) (13843/100000) (1233/12500) (234333884425953244583692953128953113233493068442163/189836876780899157722459267456842217259780000000000),
      ⟨(49927003/2500000), (100901429341216683613233701/323950227720000000000000000), (69962500/315919709), (28475531517134873658368890118526332588967/1266607770914521320782000000000000000000), (16407130634039632999030482172149556241513/520011710753178543578000000000000000000)⟩⟩,
    slabs := [⟨⟨(-19383/25000), (-37791/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩, .leaf ⟨7, by decide⟩, .leaf ⟨8, by decide⟩, .leaf ⟨9, by decide⟩]⟩,
      ⟨⟨(-37791/100000), (39/2000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨6, by decide⟩, .leaf ⟨7, by decide⟩, .leaf ⟨8, by decide⟩, .leaf ⟨9, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(13/42), (87/280)⟩, ⟨(1071859244714668009/3050312500000000000), (9705132011/20000000000)⟩, (2627737/2500000), (146737/100000), (139659/50000)⟩,
   ⟨(50995347/100000000), (131624619/100000000), (657977/20000000)⟩, (49927003/2500000), (146701/100000), (139207/50000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip260Hull1
#print axioms Sharp.UniformTail.Strip260Hull1.hull_noisy
