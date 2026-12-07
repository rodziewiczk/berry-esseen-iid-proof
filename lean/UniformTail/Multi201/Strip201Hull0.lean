module

public import UniformTail.Multi201.Strip201Hull0Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip201Hull0
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip201Hull0.txt"
private theorem count : cells.length = 30 := by decide +kernel
private def lookup (i : Fin 30) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 30) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 30 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(67/280), (101/420)⟩ ⟨(-20649/12500), (-879/25000)⟩ (12121/100000) (18941/20000) (20871/50000) (68721/100000) (12121/100000) (779/12500) (120544085003121023807322315381885109425267032902150718534054743/82458376988102036435307832317992421622891414839746400000000000),
      ⟨(18409879/625000), (2470747537977292517419103309/2692447771230000000000000000), (4027375000/21305874681), (4908236725482264073530228114166215572791155645223/261819105075756217021454770604812500000000000000), (404816805907907767442379250866171617184036564584281/11101846149842260113741731437765500000000000000000)⟩⟩,
    slabs := [⟨⟨(-20649/12500), (-124773/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨7, by decide⟩, .leaf ⟨10, by decide⟩, .leaf ⟨12, by decide⟩, .leaf ⟨14, by decide⟩, .leaf ⟨16, by decide⟩, .leaf ⟨18, by decide⟩, .leaf ⟨20, by decide⟩, .leaf ⟨22, by decide⟩, .leaf ⟨25, by decide⟩, .leaf ⟨28, by decide⟩]⟩,
      ⟨⟨(-124773/100000), (-42177/50000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨5, by decide⟩, .leaf ⟨8, by decide⟩, .leaf ⟨10, by decide⟩, .leaf ⟨12, by decide⟩, .leaf ⟨14, by decide⟩, .leaf ⟨16, by decide⟩, .leaf ⟨18, by decide⟩, .leaf ⟨20, by decide⟩, .leaf ⟨23, by decide⟩, .leaf ⟨26, by decide⟩, .leaf ⟨28, by decide⟩]⟩,
      ⟨⟨(-42177/50000), (-879/25000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨6, by decide⟩, .leaf ⟨9, by decide⟩, .leaf ⟨11, by decide⟩, .leaf ⟨13, by decide⟩, .leaf ⟨15, by decide⟩, .leaf ⟨17, by decide⟩, .leaf ⟨19, by decide⟩, .leaf ⟨21, by decide⟩, .leaf ⟨24, by decide⟩, .leaf ⟨27, by decide⟩, .leaf ⟨29, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(67/280), (101/420)⟩, ⟨(711859244714668009/1952200000000000000), (4730596173/10000000000)⟩, (968941/625000), (150947/100000), (166683/50000)⟩,
   ⟨(3769184337/8645055482), (162495713/100000000), (1687359/50000000)⟩, (18409879/625000), (75523/50000), (83189/25000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip201Hull0
#print axioms Sharp.UniformTail.Strip201Hull0.hull_noisy
