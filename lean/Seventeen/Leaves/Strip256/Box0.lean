module

public import Seventeen.CountPlacement.Strip256

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip256

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(37/32),
   [0],
   [⟨4, (32/105), (257/840), (1/4), (1649467271/5000000000), (18999668067/10000000000), (-199750000000000000000000/398993029310592592778133), 3⟩],
   [⟨4, (32/105), (257/840), (1/2), (592094089/1000000000), (18999668067/10000000000), (-7750000000000000000000/20999633121610136462007), 3⟩],
   (-57087443848719608186747903049958699773/47316707322457946225000000000000000000)⟩

theorem checked0 : input0.check 17 strip256Cell0 strip256Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(57/64),
   [],
   [⟨5, (32/105), (257/840), (-1/2), (-2405049531/5000000000), (18999668067/10000000000), (-7750000000000000000000/20999633121610136462007), 3⟩],
   [⟨5, (32/105), (257/840), 0, (101318071/10000000000), (18999668067/10000000000), (-42250000000000000000000/398993029310592592778133), 2⟩],
   (-30233517734767906029948939/48452308298196936934400000)⟩

theorem checked1 : input1.check 17 strip256Cell1 strip256Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip256Box0.domain 17)
  | 0 => some ⟨strip256Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip256Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip256Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip256
