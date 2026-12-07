module

public import UniformTail.Multi216.Strip216Hull0Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip216Hull0
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip216Hull0.txt"
private theorem count : cells.length = 3 := by decide +kernel
private def lookup (i : Fin 3) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 3) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 3 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(9/35), (31/120)⟩ ⟨(-20649/12500), (-42177/50000)⟩ (8891/100000) (95957/100000) (9819/25000) (67121/100000) (8891/100000) (1271/25000) (29631704191545021878161464263553349345162929144811/21193617013227706226030117632608837360330000000000),
      ⟨(231091851/10000000), (25984944055671389622326017/35813307240000000000000000), (172437500/878543361), (3139796178864516861156097465467713401/152545374845183158800000000000000000), (52416384609187775414725025755731601/1455974797124392080000000000000000)⟩⟩,
    slabs := [⟨⟨(-20649/12500), (-42177/50000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(9/35), (31/120)⟩, ⟨(711859244714668009/1952200000000000000), (9521936877/20000000000)⟩, (12162729/10000000), (29319/20000), (159931/50000)⟩,
   ⟨(48991229/100000000), (79134647/50000000), (2384071/100000000)⟩, (231091851/10000000), (73347/50000), (318911/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip216Hull0
#print axioms Sharp.UniformTail.Strip216Hull0.hull_noisy
