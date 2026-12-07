module

public import UniformTail.Multi204.Strip204Hull2Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip204Hull2
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip204Hull2.txt"
private theorem count : cells.length = 10 := by decide +kernel
private def lookup (i : Fin 10) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 10) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 10 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(17/70), (41/168)⟩ ⟨(-3517/100000), (137907/100000)⟩ (697/6250) (2972/3125) (2601/6250) (8577/12500) (697/6250) (117/2000) (9845969473676246053119789689231102769806228596407/6793634605875973937743901396441463576928000000000),
      ⟨(27832321/1000000), (2372804704629173414119103309/2705982954570000000000000000), (4067968750/21370141611), (15497978944654565545478275060632088784867/812677496075871855415875000000000000000), (838044445086114861734846679731918303/23051401071447731220000000000000000)⟩⟩,
    slabs := [⟨⟨(-3517/100000), (13439/20000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨7, by decide⟩, .leaf ⟨8, by decide⟩, .leaf ⟨9, by decide⟩]⟩,
      ⟨⟨(13439/20000), (102551/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨5, by decide⟩, .leaf ⟨7, by decide⟩, .leaf ⟨8, by decide⟩, .leaf ⟨9, by decide⟩]⟩,
      ⟨⟨(102551/100000), (137907/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨6, by decide⟩, .leaf ⟨7, by decide⟩, .leaf ⟨8, by decide⟩, .leaf ⟨9, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(17/70), (41/168)⟩, ⟨(711859244714668009/1952200000000000000), (9487800821/20000000000)⟩, (1464859/1000000), (150953/100000), (331743/100000)⟩,
   ⟨(22257899/50000000), (81012463/50000000), (1541629/50000000)⟩, (27832321/1000000), (30209/20000), (82633/25000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip204Hull2
#print axioms Sharp.UniformTail.Strip204Hull2.hull_noisy
