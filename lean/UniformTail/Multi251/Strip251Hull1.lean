module

public import UniformTail.Multi251.Strip251Hull1Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip251Hull1
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip251Hull1.txt"
private theorem count : cells.length = 6 := by decide +kernel
private def lookup (i : Fin 6) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 6) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 6 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(251/840), (3/10)⟩ ⟨(-40369/50000), (-47/25000)⟩ (667/5000) (93379/100000) (1541/4000) (1267/2000) (667/5000) (58/625) (3269346911817706034546148016562650182942587206902456055885109/2587738171003966786535278170105733745286929138793800000000000),
      ⟨(13204943/625000), (17412104167465197816176243/45825756950000000000000000), (4200000/19352987), (4657929079306697488431539954507511571834487201557/205847610716516292335775060821450000000000000000), (235318938095371917249624598795833981967704681343/7234182515536456065315649885500000000000000000)⟩⟩,
    slabs := [⟨⟨(-40369/50000), (-47/25000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩, .leaf ⟨5, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(251/840), (3/10)⟩, ⟨(83402281756707328692867/228886400000000000000000), (9666763839/20000000000)⟩, (694997/625000), (36703/25000), (143519/50000)⟩,
   ⟨(5024746427/9233321558), (34008589/25000000), (647013/20000000)⟩, (13204943/625000), (73419/50000), (286247/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip251Hull1
#print axioms Sharp.UniformTail.Strip251Hull1.hull_noisy
