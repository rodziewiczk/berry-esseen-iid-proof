module

public import UniformTail.Multi246.Strip246Hull2Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip246Hull2
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip246Hull2.txt"
private theorem count : cells.length = 5 := by decide +kernel
private def lookup (i : Fin 5) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 5) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 5 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(41/140), (247/840)⟩ ⟨(-40369/50000), (-47/25000)⟩ (12727/100000) (93759/100000) (9593/25000) (63603/100000) (12727/100000) (8587/100000) (883484581878413811186193427463146797741627750119187427687/690451566231617898005536684241185018586476501740000000000),
      ⟨(212354203/10000000), (1209581908780505967919103309/2870364741930000000000000000), (4577218750/21360735081), (3835842034620099433364092690228805658813758343/172215773475331040923210199380000000000000000), (12350356370910274741473646920360020181137819313723689/374102305650654570015835108130785500000000000000000)⟩⟩,
    slabs := [⟨⟨(-40369/50000), (-47/25000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(41/140), (247/840)⟩, ⟨(28490902766075948728841/72710400000000000000000), (9614598189/20000000000)⟩, (11176537/10000000), (146183/100000), (145193/50000)⟩,
   ⟨(38894861261/73477028848), (69503401/50000000), (1562959/50000000)⟩, (212354203/10000000), (73079/50000), (144951/50000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip246Hull2
#print axioms Sharp.UniformTail.Strip246Hull2.hull_noisy
