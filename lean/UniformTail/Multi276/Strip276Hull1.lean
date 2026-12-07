module

public import UniformTail.Multi276.Strip276Hull1Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip276Hull1
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip276Hull1.txt"
private theorem count : cells.length = 3 := by decide +kernel
private def lookup (i : Fin 3) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 3) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 3 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(23/70), (277/840)⟩ ⟨(4949/100000), (6813/6250)⟩ (9461/100000) (11869/12500) (6759/20000) (56377/100000) (9461/100000) (7421/100000) (664626827569/560000000000),
      ⟨(145857813/10000000), (616396335774314934919103309/2961797385330000000000000000), (9746937500/43128354843), (34859489889640262673277729772477357116087/1372605336851764835725500000000000000000), (293645792253605834248845712421868185512247/9068796324825474425322750000000000000000)⟩⟩,
    slabs := [⟨⟨(4949/100000), (6813/6250)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(23/70), (277/840)⟩, ⟨(1071859244714668009/3050312500000000000), (4892295639/10000000000)⟩, (7676727/10000000), (70087/50000), (16273/6250)⟩,
   ⟨(58551163/100000000), (65178931/50000000), (2203277/100000000)⟩, (145857813/10000000), (140203/100000), (10383/4000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip276Hull1
#print axioms Sharp.UniformTail.Strip276Hull1.hull_noisy
