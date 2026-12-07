module

public import UniformTail.Multi248.Strip248Hull1Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip248Hull1
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip248Hull1.txt"
private theorem count : cells.length = 9 := by decide +kernel
private def lookup (i : Fin 9) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 9) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 9 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(31/105), (83/280)⟩ ⟨(-40369/50000), (-47/25000)⟩ (3361/25000) (93383/100000) (38871/100000) (63877/100000) (3361/25000) (9199/100000) (257074239029917581055826935128144236247329104661099813990817/201965744483332658385669609045317635889295651282700000000000),
      ⟨(3375673/156250), (129319325139269618413233701/319677571990000000000000000), (1021937500/4739223699), (2019657444833326583856696090453176358892956512827/90463486261472135083286306781300000000000000000), (7327972701515103593891925558961672825923467260757/224599318402240095639746073779700000000000000000)⟩⟩,
    slabs := [⟨⟨(-40369/50000), (-47/25000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩, .leaf ⟨6, by decide⟩, .leaf ⟨7, by decide⟩, .leaf ⟨8, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(31/105), (83/280)⟩, ⟨(83402281756707328692867/228886400000000000000000), (9666763839/20000000000)⟩, (177667/156250), (18411/12500), (7259/2500)⟩,
   ⟨(4895650928/9144766935), (137247733/100000000), (3281149/100000000)⟩, (3375673/156250), (29457/20000), (289069/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip248Hull1
#print axioms Sharp.UniformTail.Strip248Hull1.hull_noisy
