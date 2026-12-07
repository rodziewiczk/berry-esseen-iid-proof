module

public import UniformTail.Multi251.Strip251Hull3Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip251Hull3
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip251Hull3.txt"
private theorem count : cells.length = 5 := by decide +kernel
private def lookup (i : Fin 5) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 5) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 5 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(251/840), (3/10)⟩ ⟨(-189/100000), (119017/100000)⟩ (10519/100000) (2961/3125) (36217/100000) (12283/20000) (10519/100000) (7267/100000) (7878253067255395566359922632399773854151195050369/6234542267831970747859149070536047399600000000000),
      ⟨(92215037/5000000), (17412104167465197816176243/45825756950000000000000000), (5250000/24357847), (15586355669579926869647872676340118499/677735797951692670675000000000000000), (50746842903606901848975159921900022573/1524394365390757498500000000000000000)⟩⟩,
    slabs := [⟨⟨(-189/100000), (119017/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(251/840), (3/10)⟩, ⟨(69820598821888108729/195220000000000000000), (9666763839/20000000000)⟩, (4853423/5000000), (5691/4000), (141919/50000)⟩,
   ⟨(26560623/50000000), (27892637/20000000), (642153/25000000)⟩, (92215037/5000000), (142373/100000), (283063/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip251Hull3
#print axioms Sharp.UniformTail.Strip251Hull3.hull_noisy
