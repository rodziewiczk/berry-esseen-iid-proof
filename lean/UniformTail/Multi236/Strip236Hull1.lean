module

public import UniformTail.Multi236.Strip236Hull1Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip236Hull1
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip236Hull1.txt"
private theorem count : cells.length = 4 := by decide +kernel
private def lookup (i : Fin 4) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 4) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 4 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(59/210), (79/280)⟩ ⟨(-16481/20000), (-1299/100000)⟩ (11353/100000) (47249/50000) (36733/100000) (62783/100000) (11353/100000) (7299/100000) (124473948353850868139726065575331144562306500653905008221/94635368919811973173289860079020360402981932376953125000),
      ⟨(108664059/5000000), (161258522457322553213233701/315029760500000000000000000), (330812500/1586531261), (48453308886943730264724408360458424526326749377/2197008291459214688645048203800000000000000000), (2809572010900006040283378360125952373570553789/81901918440521348117147400600000000000000000)⟩⟩,
    slabs := [⟨⟨(-16481/20000), (-1299/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(59/210), (79/280)⟩, ⟨(208638687300923246667/531884000000000000000), (9595314011/20000000000)⟩, (5719161/5000000), (28383/20000), (295361/100000)⟩,
   ⟨(784252574/1509625935), (2267863/1562500), (2865433/100000000)⟩, (108664059/5000000), (14197/10000), (36837/12500)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip236Hull1
#print axioms Sharp.UniformTail.Strip236Hull1.hull_noisy
