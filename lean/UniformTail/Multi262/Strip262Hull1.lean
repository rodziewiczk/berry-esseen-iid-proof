module

public import UniformTail.Multi262.Strip262Hull1Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip262Hull1
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip262Hull1.txt"
private theorem count : cells.length = 9 := by decide +kernel
private def lookup (i : Fin 9) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 9) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 9 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(131/420), (263/840)⟩ ⟨(-77303/100000), (1051/50000)⟩ (13673/100000) (46533/50000) (18921/50000) (3853/6250) (13673/100000) (9849/100000) (1071376077388206187290376128841203638142718487836853/871959668007051423598450208433497563094745000000000),
      ⟨(24506257/1250000), (78960650836715522756282119/265603845780000000000000000), (9484437500/42672165039), (58130645950400628312664926565713672565183/2562241609298052343389000000000000000000), (26821015813578802616998119923569176267827/851529716687541784893000000000000000000)⟩⟩,
    slabs := [⟨⟨(-77303/100000), (1051/50000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩, .leaf ⟨6, by decide⟩, .leaf ⟨7, by decide⟩, .leaf ⟨8, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(131/420), (263/840)⟩, ⟨(1071859244714668009/3050312500000000000), (9705132011/20000000000)⟩, (1289803/1250000), (7317/5000), (55471/20000)⟩,
   ⟨(12876519/25000000), (130979543/100000000), (3237721/100000000)⟩, (24506257/1250000), (5857/4000), (276463/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip262Hull1
#print axioms Sharp.UniformTail.Strip262Hull1.hull_noisy
