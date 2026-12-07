module

public import UniformTail.Multi199.Strip199Hull1Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip199Hull1
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip199Hull1.txt"
private theorem count : cells.length = 5 := by decide +kernel
private def lookup (i : Fin 5) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 5) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 5 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(199/840), (5/21)⟩ ⟨(-3517/100000), (5441/4000)⟩ (5019/50000) (11951/12500) (19933/50000) (16787/25000) (5019/50000) (5121/100000) (21446476971024053194092517469723607067891611683363/14527373416013422710677740091811968831559375000000),
      ⟨(282245551/10000000), (2537143166934371919619103309/2683281573000000000000000000), (4000000000/21426041007), (1549586497708098422472292276459943342033/81207690967183110397200000000000000000), (95028701499709267329279803080437726379/2540445237426181302000000000000000000)⟩⟩,
    slabs := [⟨⟨(-3517/100000), (5441/4000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(199/840), (5/21)⟩, ⟨(72694968610474829089/195220000000000000000), (945445737/2000000000)⟩, (14855029/10000000), (9187/6250), (332553/100000)⟩,
   ⟨(22371527/50000000), (16615507/10000000), (1414873/50000000)⟩, (282245551/10000000), (73547/50000), (331743/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip199Hull1
#print axioms Sharp.UniformTail.Strip199Hull1.hull_noisy
