module

public import UniformTail.Multi276.Strip276Hull0Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip276Hull0
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip276Hull0.txt"
private theorem count : cells.length = 23 := by decide +kernel
private def lookup (i : Fin 23) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 23) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 23 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(23/70), (277/840)⟩ ⟨(-37753/25000), (99/2000)⟩ (12661/100000) (93369/100000) (36833/100000) (29541/50000) (12661/100000) (4883/50000) (664626827569/560000000000),
      ⟨(172777279/10000000), (616396335774314934919103309/2961797385330000000000000000), (9746937500/42809366313), (4288048214734709967607371849119002172521/178960936578362430057300000000000000000), (330514948359743334656202264975289719557779/10639982215323742087663500000000000000000)⟩⟩,
    slabs := [⟨⟨(-37753/25000), (-224043/200000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨6, by decide⟩, .leaf ⟨8, by decide⟩, .leaf ⟨10, by decide⟩, .leaf ⟨12, by decide⟩, .leaf ⟨13, by decide⟩, .leaf ⟨14, by decide⟩, .leaf ⟨15, by decide⟩, .leaf ⟨17, by decide⟩, .leaf ⟨20, by decide⟩]⟩,
      ⟨⟨(-224043/200000), (-73031/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨6, by decide⟩, .leaf ⟨8, by decide⟩, .leaf ⟨10, by decide⟩, .leaf ⟨12, by decide⟩, .leaf ⟨13, by decide⟩, .leaf ⟨14, by decide⟩, .leaf ⟨15, by decide⟩, .leaf ⟨18, by decide⟩, .leaf ⟨21, by decide⟩]⟩,
      ⟨⟨(-73031/100000), (99/2000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨5, by decide⟩, .leaf ⟨7, by decide⟩, .leaf ⟨9, by decide⟩, .leaf ⟨11, by decide⟩, .leaf ⟨12, by decide⟩, .leaf ⟨13, by decide⟩, .leaf ⟨14, by decide⟩, .leaf ⟨16, by decide⟩, .leaf ⟨19, by decide⟩, .leaf ⟨22, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(23/70), (277/840)⟩, ⟨(1071859244714668009/3050312500000000000), (4892295639/10000000000)⟩, (9093541/10000000), (146059/100000), (132483/50000)⟩,
   ⟨(6876711/12500000), (15819293/12500000), (2926607/100000000)⟩, (172777279/10000000), (2921/2000), (264283/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip276Hull0
#print axioms Sharp.UniformTail.Strip276Hull0.hull_noisy
