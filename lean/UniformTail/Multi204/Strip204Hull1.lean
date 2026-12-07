module

public import UniformTail.Multi204.Strip204Hull1Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip204Hull1
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip204Hull1.txt"
private theorem count : cells.length = 10 := by decide +kernel
private def lookup (i : Fin 10) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 10) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 10 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(17/70), (41/168)⟩ ⟨(-16871/20000), (-879/25000)⟩ (13017/100000) (47137/50000) (21013/50000) (67947/100000) (13017/100000) (6801/100000) (16175386196666931132317556458230570807777733668160899444292239/11188901616319535343349388665425924534133247794812756000000000),
      ⟨(294556677/10000000), (2372804704629173414119103309/2705982954570000000000000000), (1627187500/8504202987), (133201209718089706468445103159832434930157711843009/7082040630412488195334475594239500000000000000000), (107509551893480038366233325614161496785828468717681/2986497449282990081848802366751750000000000000000)⟩⟩,
    slabs := [⟨⟨(-16871/20000), (-87871/200000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩, .leaf ⟨6, by decide⟩, .leaf ⟨7, by decide⟩, .leaf ⟨8, by decide⟩]⟩,
      ⟨⟨(-87871/200000), (-879/25000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩, .leaf ⟨6, by decide⟩, .leaf ⟨7, by decide⟩, .leaf ⟨9, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(17/70), (41/168)⟩, ⟨(711859244714668009/1952200000000000000), (9487800821/20000000000)⟩, (15502983/10000000), (75787/50000), (329753/100000)⟩,
   ⟨(3769184337/8645055482), (159708337/100000000), (716093/20000000)⟩, (294556677/10000000), (75797/50000), (164077/50000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip204Hull1
#print axioms Sharp.UniformTail.Strip204Hull1.hull_noisy
