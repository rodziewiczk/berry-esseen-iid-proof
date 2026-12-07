module

public import UniformTail.Multi248.Strip248Hull2Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip248Hull2
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip248Hull2.txt"
private theorem count : cells.length = 12 := by decide +kernel
private def lookup (i : Fin 12) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 12) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 12 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(31/105), (83/280)⟩ ⟨(-40369/50000), (-47/25000)⟩ (6743/50000) (93397/100000) (38779/100000) (63733/100000) (6743/50000) (181/2000) (23676701409303551687957108824091377942358514166481/18621193598726107515866126168449196291818750000000),
      ⟨(53186567/2500000), (129319325139269618413233701/319677571990000000000000000), (1021937500/4738728113), (2979390975796177202538580186951871406691/137110468310308252098500000000000000000), (357635409141508616869106596962917208891/11044541441666861768500000000000000000)⟩⟩,
    slabs := [⟨⟨(-40369/50000), (-40463/100000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩, .leaf ⟨6, by decide⟩, .leaf ⟨7, by decide⟩, .leaf ⟨8, by decide⟩, .leaf ⟨9, by decide⟩, .leaf ⟨10, by decide⟩]⟩,
      ⟨⟨(-40463/100000), (-47/25000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩, .leaf ⟨6, by decide⟩, .leaf ⟨7, by decide⟩, .leaf ⟨8, by decide⟩, .leaf ⟨9, by decide⟩, .leaf ⟨11, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(31/105), (83/280)⟩, ⟨(28490902766075948728841/72710400000000000000000), (9614598189/20000000000)⟩, (2799293/2500000), (18389/12500), (145017/50000)⟩,
   ⟨(9883283/20000000), (137271483/100000000), (3291263/100000000)⟩, (53186567/2500000), (3677/2500), (57749/20000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip248Hull2
#print axioms Sharp.UniformTail.Strip248Hull2.hull_noisy
