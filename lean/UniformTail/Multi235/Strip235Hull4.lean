module

public import UniformTail.Multi235.Strip235Hull4Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip235Hull4
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip235Hull4.txt"
private theorem count : cells.length = 9 := by decide +kernel
private def lookup (i : Fin 9) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 9) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 9 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(47/168), (59/210)⟩ ⟨(-16481/20000), (-1299/100000)⟩ (13547/100000) (23373/25000) (4583/12500) (33059/50000) (13547/100000) (8619/100000) (3891683531524799981596800083899919753393061572177687114513000235661/2957236881672035417477556419721148697121459776663222482725000000000),
      ⟨(47377431/2000000), (1476711628846942680019103309/2831624975340000000000000000), (8909000000/42596647317), (39429825088960472233034085596281982628286130355509633103/1853312943550986579938576319718328891800000000000000000), (50598354240494073528475214359315610329472495038162885630249/1513039752112162414364642711254075684479000000000000000000)⟩⟩,
    slabs := [⟨⟨(-16481/20000), (-1299/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩, .leaf ⟨6, by decide⟩, .leaf ⟨7, by decide⟩, .leaf ⟨8, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(47/168), (59/210)⟩, ⟨(7570696161468772625729/18177600000000000000000), (905775561/2000000000)⟩, (2493549/2000000), (141253/100000), (303019/100000)⟩,
   ⟨(4193571851/8888272286), (105155549971/72462044880), (3408963/100000000)⟩, (47377431/2000000), (70671/50000), (301803/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip235Hull4
#print axioms Sharp.UniformTail.Strip235Hull4.hull_noisy
