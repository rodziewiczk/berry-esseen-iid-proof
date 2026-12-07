module

public import UniformTail.Multi218.Strip218Hull3Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip218Hull3
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip218Hull3.txt"
private theorem count : cells.length = 15 := by decide +kernel
private def lookup (i : Fin 15) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 15) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 15 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(109/420), (73/280)⟩ ⟨(-83667/100000), (-107/5000)⟩ (13719/100000) (46881/50000) (2689/6250) (34469/50000) (13719/100000) (989/12500) (24043095918890831714875753677874916308446364039200548047/17379595259676139995333970080798187061265943360000000000),
      ⟨(16900101/625000), (71923252928133985137744567/102439006250000000000000000), (26234375/131196373), (2769872994510884811756351481627211062889259723/138706288044152856799454735937500000000000000), (678311403996966861264217327216014095959109717/19590126895748297201977591210937500000000000)⟩⟩,
    slabs := [⟨⟨(-83667/100000), (-85807/200000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩, .leaf ⟨7, by decide⟩, .leaf ⟨10, by decide⟩, .leaf ⟨12, by decide⟩, .leaf ⟨13, by decide⟩, .leaf ⟨14, by decide⟩]⟩,
      ⟨⟨(-85807/200000), (-90087/400000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨6, by decide⟩, .leaf ⟨8, by decide⟩, .leaf ⟨11, by decide⟩, .leaf ⟨12, by decide⟩, .leaf ⟨13, by decide⟩, .leaf ⟨14, by decide⟩]⟩,
      ⟨⟨(-90087/400000), (-107/5000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨6, by decide⟩, .leaf ⟨9, by decide⟩, .leaf ⟨11, by decide⟩, .leaf ⟨12, by decide⟩, .leaf ⟨13, by decide⟩, .leaf ⟨14, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(109/420), (73/280)⟩, ⟨(72694968610474829089/195220000000000000000), (945445737/2000000000)⟩, (889479/625000), (154203/100000), (9984/3125)⟩,
   ⟨(2176487537/4486132475), (37838553/25000000), (902707/25000000)⟩, (16900101/625000), (617/400), (9984/3125)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip218Hull3
#print axioms Sharp.UniformTail.Strip218Hull3.hull_noisy
