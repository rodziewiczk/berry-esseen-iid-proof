module

public import UniformTail.Multi277.Strip277Hull0Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip277Hull0
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip277Hull0.txt"
private theorem count : cells.length = 23 := by decide +kernel
private def lookup (i : Fin 23) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 23) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 23 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(277/840), (139/420)⟩ ⟨(-14967/10000), (5621/100000)⟩ (12559/100000) (23351/25000) (36719/100000) (58853/100000) (12559/100000) (609/6250) (20720593169/17500000000),
      ⟨(171031407/10000000), (600034744188275233819103309/2964502488150000000000000000), (9764750000/42821694027), (128547008438854032151281886947784678153157/5340142651813249043389500000000000000000), (9801753652629958664921612275653104956723/315908161331086949341500000000000000000)⟩⟩,
    slabs := [⟨⟨(-14967/10000), (-443389/400000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩, .leaf ⟨7, by decide⟩, .leaf ⟨9, by decide⟩, .leaf ⟨11, by decide⟩, .leaf ⟨13, by decide⟩, .leaf ⟨14, by decide⟩, .leaf ⟨15, by decide⟩, .leaf ⟨17, by decide⟩, .leaf ⟨20, by decide⟩]⟩,
      ⟨⟨(-443389/400000), (-144049/200000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩, .leaf ⟨7, by decide⟩, .leaf ⟨9, by decide⟩, .leaf ⟨11, by decide⟩, .leaf ⟨13, by decide⟩, .leaf ⟨14, by decide⟩, .leaf ⟨15, by decide⟩, .leaf ⟨18, by decide⟩, .leaf ⟨21, by decide⟩]⟩,
      ⟨⟨(-144049/200000), (5621/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨6, by decide⟩, .leaf ⟨8, by decide⟩, .leaf ⟨10, by decide⟩, .leaf ⟨12, by decide⟩, .leaf ⟨13, by decide⟩, .leaf ⟨14, by decide⟩, .leaf ⟨16, by decide⟩, .leaf ⟨19, by decide⟩, .leaf ⟨22, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(277/840), (139/420)⟩, ⟨(1071859244714668009/3050312500000000000), (4892295639/10000000000)⟩, (9001653/10000000), (145909/100000), (264303/100000)⟩,
   ⟨(27646997/50000000), (126281389/100000000), (2898653/100000000)⟩, (171031407/10000000), (2919/2000), (263351/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip277Hull0
#print axioms Sharp.UniformTail.Strip277Hull0.hull_noisy
