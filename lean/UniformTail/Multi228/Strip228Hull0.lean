module

public import UniformTail.Multi228.Strip228Hull0Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip228Hull0
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip228Hull0.txt"
private theorem count : cells.length = 4 := by decide +kernel
private def lookup (i : Fin 4) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 4) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 4 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(19/70), (229/840)⟩ ⟨(-32967/20000), (-41699/50000)⟩ (9827/100000) (47697/50000) (48/125) (32793/50000) (9827/100000) (1501/25000) (4228398610684910893329786709660457308994194412871589/3139783731050501896653230154414823803345600000000000),
      ⟨(215347159/10000000), (150960763056747326156282119/255039192450000000000000000), (874493750/4297905297), (304242706522730162951793584946837671/14281470444640175962500000000000000), (7084441212249596097345522691404350833411/203176924051846961784750000000000000000)⟩⟩,
    slabs := [⟨⟨(-32967/20000), (-41699/50000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(19/70), (229/840)⟩, ⟨(711859244714668009/1952200000000000000), (9595314011/20000000000)⟩, (11334061/10000000), (3631/2500), (61473/20000)⟩,
   ⟨(50031621/100000000), (151030101/100000000), (254183/10000000)⟩, (215347159/10000000), (145303/100000), (306653/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip228Hull0
#print axioms Sharp.UniformTail.Strip228Hull0.hull_noisy
