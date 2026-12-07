module

public import UniformTail.Multi253.Strip253Hull1Data
public import UniformTail.CheckedFamily
public import UniformTail.CellFile
public import UniformTail.WindowBlock
public import UniformTail.Windows.Catalog

@[expose] public section
namespace Sharp.UniformTail.Strip253Hull1
open Sharp.FixedIndex
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def cells : List Cell := uniform_cells% "Strip253Hull1.txt"
private theorem count : cells.length = 5 := by decide +kernel
private def lookup (i : Fin 5) : Cell := cells[i.val]'(by rw [count]; exact i.isLt)
private theorem all_valid : cells.all Cell.check := by decide +kernel
private theorem valid (i : Fin 5) : (lookup i).Checked :=
  Cell.check_sound (List.all_eq_true.mp all_valid _ (List.getElem_mem ..))
private def family : Family 5 :=
  { group := ⟨19,
      Cell.domainFromBounds 19 ⟨(253/840), (127/420)⟩ ⟨(-40369/50000), (-47/25000)⟩ (331/2500) (23349/25000) (38301/100000) (12587/20000) (331/2500) (581/6250) (1794298505010612244620375709526672690518197265179917227420559/1427354864749439850037469952909953787570387845721276562500000),
      ⟨(103756853/5000000), (1053455393473228060219103309/2893522939650000000000000000), (4651375000/21344924349), (62462034477244811657167221490048135542260585916337/2743151864703544126603150770169500000000000000000), (49735259581434972996779469946925374896929346263599/1533621240582842121643186978633350000000000000000)⟩⟩,
    slabs := [⟨⟨(-40369/50000), (-47/25000)⟩, [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩, .leaf ⟨2, by decide⟩, .leaf ⟨3, by decide⟩, .leaf ⟨4, by decide⟩]⟩] }
private def entry : Entrance := ⟨⟨⟨(253/840), (127/420)⟩, ⟨(108422066389888108729/300964273344000000000), (9666763839/20000000000)⟩, (5460887/5000000), (146453/100000), (3563/1250)⟩,
   ⟨(2518737323/4616660779), (33820281/25000000), (1598811/50000000)⟩, (103756853/5000000), (18321/12500), (284259/100000)⟩
private def branch : SurvivingBranch := ⟨problem,history,final,lastRadii,lastSteps⟩
private theorem route : branch.Checked entry family.group :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, binary_valid, checked, guarded,
   last_radii, last_geometry, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem hull_noisy : NoisyHullExcluded problem := noisy_family_excluded (b:=branch) (family:=family)
  (lookup:=lookup) route (by decide +kernel) (by decide +kernel) (by decide +kernel) valid

end Sharp.UniformTail.Strip253Hull1
#print axioms Sharp.UniformTail.Strip253Hull1.hull_noisy
