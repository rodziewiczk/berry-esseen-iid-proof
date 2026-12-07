module

public import Step15.CountPlacement.Strip393

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip393

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(57/64),
   [],
   [⟨7, (131/280), (197/420), (-1/2), (-5064192619/10000000000), (9663888001/5000000000), (-585937500000000000000/2113975499795666950289), 2⟩],
   [⟨7, (131/280), (787/1680), 0, 0, (19326332337/10000000000), (-117187500000000000000/8455270396931551709803), 2⟩, ⟨7, (787/1680), (197/420), 0, 0, (9663888001/5000000000), (-39062500000000000000/2113975499795666950289), 2⟩],
   (-336130210461193492227285417961858119/12031772299215988827250000000000000000)⟩

theorem checked0 : input0.check 15 strip393Cell0 strip393Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(57/64),
   [],
   [⟨7, (131/280), (787/1680), 0, 0, (19326332337/10000000000), (-117187500000000000000/8455270396931551709803), 2⟩, ⟨7, (787/1680), (197/420), 0, 0, (9663888001/5000000000), (-39062500000000000000/2113975499795666950289), 2⟩],
   [⟨7, (131/280), (197/420), (1/2), (4988766193/10000000000), (9663888001/5000000000), (203125000000000000000/845590200087928131963), 3⟩],
   (7660343498607340443/15217676259489062500)⟩

theorem checked1 : input1.check 15 strip393Cell1 strip393Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip393Box0.domain 15)
  | 0 => some ⟨strip393Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip393Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip393Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step15.Leaves.Strip393
