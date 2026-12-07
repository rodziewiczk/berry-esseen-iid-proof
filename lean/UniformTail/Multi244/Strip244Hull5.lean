module

public import UniformTail.Multi244.Strip244Hull5Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip244Hull5
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip244Hull5.txt"
private theorem count : cells.length = 5 := by decide +kernel
private def lookup (i : Fin 5) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 5) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 5 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(61/210), (7/24)⟩ ⟨(-807/100000), (12219/10000)⟩ (10849/100000) (47349/50000) (743/2000) (31451/50000) (10849/100000) (1803/25000) (1408406258810690415998420254626218023079577178931479/1094534539983124317656152245570922497207660000000000),
      ⟨(197336109/10000000), (179452888098226481445586187/409076704350000000000000000), (185937500/875796273), (18242242333052071960935870759515374953461/817739490795119027113500000000000000000), (8737624332651692286002397551569950761/260383050756224914500000000000000000)⟩⟩,
    slabs := [⟨⟨(-807/100000), (12219/10000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(61/210), (7/24)⟩, ⟨(69820598821888108729/195220000000000000000), (9642064131/20000000000)⟩, (10386111/10000000), (71807/50000), (18201/6250)⟩,
   ⟨(51597497/100000000), (222201/156250), (2689303/100000000)⟩, (197336109/10000000), (143667/100000), (290243/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip244Hull5
#print axioms Sharp.UniformTail.Strip244Hull5.hull_noisy
