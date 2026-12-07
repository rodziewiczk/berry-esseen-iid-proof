module

public import UniformTail.Multi232.Strip232Hull1Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip232Hull1
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip232Hull1.txt"
private theorem count : cells.length = 4 := by decide +kernel
private def lookup (i : Fin 4) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 4) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 4 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(29/105), (233/840)⟩ ⟨(-83399/100000), (-1961/100000)⟩ (1313/12500) (94909/100000) (17727/50000) (30817/50000) (1313/12500) (6627/100000) (604855423441894766899145106281105407342185719502463615401833/454448160253616313095679906007511094567761501440650000000000),
      ⟨(217592313/10000000), (1554186897110061783319103309/2820548484180000000000000000), (4419718750/21458156391), (1353412135101153909356270972287588735297/61135837754984171277000000000000000000), (209311370575347189312178493842269462710711/5964508842110064056029800000000000000000)⟩⟩,
    slabs := [⟨⟨(-83399/100000), (-1961/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(29/105), (233/840)⟩, ⟨(208638687300923246667/531884000000000000000), (9595314011/20000000000)⟩, (11452227/10000000), (17371/12500), (295361/100000)⟩,
   ⟨(1162279131/2238530543), (147992631/100000000), (1342049/50000000)⟩, (217592313/10000000), (5559/4000), (295029/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip232Hull1
#print axioms Sharp.UniformTail.Strip232Hull1.hull_noisy
