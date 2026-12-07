module

public import UniformTail.Multi219.Strip219Hull9Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip219Hull9
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip219Hull9.txt"
private theorem count : cells.length = 8 := by decide +kernel
private def lookup (i : Fin 8) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 8) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 8 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(73/280), (11/42)⟩ ⟨(-2141/100000), (134367/100000)⟩ (372/3125) (94599/100000) (41457/100000) (34159/50000) (372/3125) (1707/25000) (508251584868348859297257508821847781095879801843811/368128951119872907254542811998459939022205000000000),
      ⟨(250143683/10000000), (1912801519463577897619103309/2769927797070000000000000000), (4262500000/21357805077), (98167723164355393506019020886091657293903/4922934974035969452455250000000000000000), (135823260667089378597181153067785314553529/3906978915368903739230250000000000000000)⟩⟩,
    slabs := [⟨⟨(-2141/100000), (66113/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨5, by decide⟩, .leaf ⟨6, by decide⟩, .leaf ⟨7, by decide⟩]⟩,
      ⟨⟨(66113/100000), (134367/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩, .leaf ⟨6, by decide⟩, .leaf ⟨7, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(73/280), (11/42)⟩, ⟨(711859244714668009/1952200000000000000), (596849923/1250000000)⟩, (13165457/10000000), (151173/100000), (319091/100000)⟩,
   ⟨(9267803/20000000), (598094/390625), (1569603/50000000)⟩, (250143683/10000000), (151157/100000), (9942/3125)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip219Hull9
#print axioms Sharp.UniformTail.Strip219Hull9.hull_noisy
