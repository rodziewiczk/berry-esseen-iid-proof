module

public import UniformTail.Multi217.Strip217Hull3Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip217Hull3
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip217Hull3.txt"
private theorem count : cells.length = 4 := by decide +kernel
private def lookup (i : Fin 4) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 4) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 4 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(31/120), (109/420)⟩ ⟨(-83667/100000), (-107/5000)⟩ (11701/100000) (23629/25000) (35733/100000) (65013/100000) (11701/100000) (6809/100000) (35848637637285646139301121394323892921335461060043840019764831/25795398285041811712160309786276383504797510255521700000000000),
      ⟨(257437593/10000000), (1971274220000657299819103309/2761752161700000000000000000), (1694950000/8546142969), (85984660950139372373867699287587945015991700851739/4164003397731837637748341778193000000000000000000), (12122927561179315491291091661432671575961953695909/341624478422740630493046847617000000000000000000)⟩⟩,
    slabs := [⟨⟨(-83667/100000), (-107/5000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(31/120), (109/420)⟩, ⟨(1239025825575897012889/2908416000000000000000), (4444136143/10000000000)⟩, (13549347/10000000), (69073/50000), (156679/50000)⟩,
   ⟨(4193571851/8888272286), (153940109/100000000), (620991/20000000)⟩, (257437593/10000000), (34561/25000), (62451/20000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip217Hull3
#print axioms Sharp.UniformTail.Strip217Hull3.hull_noisy
