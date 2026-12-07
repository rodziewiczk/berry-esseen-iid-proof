module

public import UniformTail.Multi219.Strip219Hull6Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip219Hull6
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip219Hull6.txt"
private theorem count : cells.length = 4 := by decide +kernel
private def lookup (i : Fin 4) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 4) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 4 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(73/280), (11/42)⟩ ⟨(-83667/100000), (-107/5000)⟩ (3441/25000) (46853/50000) (39473/100000) (3447/5000) (3441/25000) (2/25) (11361/8000),
      ⟨(269629589/10000000), (1912801519463577897619103309/2769927797070000000000000000), (8525000000/42507141957), (36966555945109542389135580444044115266077072289231662322357/1832703514557360995955113455457074839988500000000000000000), (34219892334872095229667461764350538808624074476308742459913/986017598186853720195963038618345998509750000000000000000)⟩⟩,
    slabs := [⟨⟨(-83667/100000), (-107/5000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(73/280), (11/42)⟩, ⟨(241729493761131127087/593550545796800000000), (4449664531/10000000000)⟩, (14191031/10000000), (146247/100000), (320279/100000)⟩,
   ⟨(4024246593/8645055482), (109365325753/71194632496), (3611923/100000000)⟩, (269629589/10000000), (146359/100000), (159377/50000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip219Hull6
#print axioms Sharp.UniformTail.Strip219Hull6.hull_noisy
