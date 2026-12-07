module

public import UniformTail.Multi210.Strip210Hull3Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip210Hull3
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip210Hull3.txt"
private theorem count : cells.length = 5 := by decide +kernel
private def lookup (i : Fin 5) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 5) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 5 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(1/4), (211/840)⟩ ⟨(-16871/20000), (-879/25000)⟩ (5931/50000) (94631/100000) (7783/20000) (2074/3125) (5931/50000) (6533/100000) (311085652175423470053197608743251654170145603693821695149931/219000561902218756129787701454761912205170447967412500000000),
      ⟨(272733429/10000000), (2182861234247935207519103309/2732296424760000000000000000), (414746875/2134168344), (17520044952177500490383016116380952976413635837393/884171040654559510227380417622000000000000000000), (358435839458114881948844169035404471845425038248587/9962741653947415209852534028554000000000000000000)⟩⟩,
    slabs := [⟨⟨(-16871/20000), (-879/25000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(1/4), (211/840)⟩, ⟨(129721746608132740863/308288000000000000000), (4444136143/10000000000)⟩, (14354391/10000000), (144997/100000), (80439/25000)⟩,
   ⟨(4094493885/8805754933), (31532671/20000000), (20077/625000)⟩, (272733429/10000000), (18123/12500), (320411/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip210Hull3
#print axioms Sharp.UniformTail.Strip210Hull3.hull_noisy
