module

public import UniformTail.Multi264.Strip264Hull2Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip264Hull2
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip264Hull2.txt"
private theorem count : cells.length = 3 := by decide +kernel
private def lookup (i : Fin 3) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 3) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 3 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(11/35), (53/168)⟩ ⟨(2101/100000), (11369/10000)⟩ (9997/100000) (94831/100000) (17407/50000) (58801/100000) (9997/100000) (739/10000) (684595073521/560000000000),
      ⟨(163402299/10000000), (829901779716791348119103309/2927643037200000000000000000), (9523437500/43051113693), (64748190201303383726351811078461166313/2671081254884876148000000000000000000), (605153972981728613906224907017868451739/18453696704723980476000000000000000000)⟩⟩,
    slabs := [⟨⟨(2101/100000), (11369/10000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(11/35), (53/168)⟩, ⟨(1071859244714668009/3050312500000000000), (9705132011/20000000000)⟩, (8600121/10000000), (17599/12500), (27113/10000)⟩,
   ⟨(11177833/20000000), (1345393/1000000), (2378427/100000000)⟩, (163402299/10000000), (140841/100000), (1691/625)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip264Hull2
#print axioms Sharp.UniformTail.Strip264Hull2.hull_noisy
