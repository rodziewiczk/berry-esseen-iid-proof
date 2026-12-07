module

public import UniformTail.Multi199.Strip199Hull0Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip199Hull0
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip199Hull0.txt"
private theorem count : cells.length = 16 := by decide +kernel
private def lookup (i : Fin 16) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 16) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 16 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(199/840), (5/21)⟩ ⟨(-20649/12500), (-879/25000)⟩ (11487/100000) (5937/6250) (20457/50000) (13611/20000) (11487/100000) (5831/100000) (605614943676817982673548734575488085001208282739661349946587/411121841472179565052291896085255694370445136975845312500000),
      ⟨(18409879/625000), (2537143166934371919619103309/2683281573000000000000000000), (4000000000/21338856189), (1789918221375475657370522540779344519708060460303/95453761995915998711964069308400000000000000000), (18350408987487446963846908431969423702127081423/496730329092341818281667566000000000000000000)⟩⟩,
    slabs := [⟨⟨(-20649/12500), (-42177/50000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨6, by decide⟩, .leaf ⟨8, by decide⟩, .leaf ⟨10, by decide⟩, .leaf ⟨12, by decide⟩, .leaf ⟨14, by decide⟩]⟩,
      ⟨⟨(-42177/50000), (-879/25000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨5, by decide⟩, .leaf ⟨7, by decide⟩, .leaf ⟨9, by decide⟩, .leaf ⟨11, by decide⟩, .leaf ⟨13, by decide⟩, .leaf ⟨15, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(199/840), (5/21)⟩, ⟨(72694968610474829089/195220000000000000000), (945445737/2000000000)⟩, (968941/625000), (149179/100000), (166683/50000)⟩,
   ⟨(3769184337/8645055482), (164391051/100000000), (1612571/50000000)⟩, (18409879/625000), (29843/20000), (333163/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip199Hull0
#print axioms Sharp.UniformTail.Strip199Hull0.hull_noisy
