module

public import UniformTail.Multi234.Strip234Hull0Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip234Hull0
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip234Hull0.txt"
private theorem count : cells.length = 3 := by decide +kernel
private def lookup (i : Fin 3) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 3) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 3 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(39/140), (47/168)⟩ ⟨(-16351/10000), (-20601/25000)⟩ (10327/100000) (95089/100000) (19053/50000) (64859/100000) (10327/100000) (407/6250) (130276894117169230369603604664125980739261016899567/98465582023519483270295356851764608315992000000000),
      ⟨(20888239/1000000), (1502316636922982381119103309/2827957522950000000000000000), (2221484375/10735422642), (43078702216317874650212477356641624607511/1991545781252581799755125000000000000000), (108868122175059437296604598957440496950291/3173713965200850001460250000000000000000)⟩⟩,
    slabs := [⟨⟨(-16351/10000), (-20601/25000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(39/140), (47/168)⟩, ⟨(69820598821888108729/195220000000000000000), (9595314011/20000000000)⟩, (1099381/1000000), (14499/10000), (150799/50000)⟩,
   ⟨(50509459/100000000), (29504241/20000000), (328319/12500000)⟩, (20888239/1000000), (72503/50000), (300909/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip234Hull0
#print axioms Sharp.UniformTail.Strip234Hull0.hull_noisy
