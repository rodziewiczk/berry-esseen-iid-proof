module

public import Seventeen.CountPlacement.Strip303

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip303

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(73/64),
   [(-1/8), (12179/8192)],
   [⟨5, (101/280), (38/105), 0, (45465297/1000000000), (19813644261/10000000000), (-11000000000000000000000/18913024063028448583839), 3⟩],
   [⟨5, (101/280), (38/105), (1/2), (1399528119/2500000000), (19813644261/10000000000), (-68500000000000000000000/208043264693312934422229), 3⟩],
   (-3188150086612849427537732739108247879923/3144901565406265318874000000000000000000)⟩

theorem checked0 : input0.check 17 strip303Cell0 strip303Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(29/32),
   [],
   [⟨6, (101/280), (38/105), (-1/2), (-5042996029/10000000000), (19813644261/10000000000), (-68500000000000000000000/208043264693312934422229), 3⟩],
   [⟨6, (101/280), (607/1680), 0, 0, (19806575123/10000000000), (-29875000000000000000000/415938077558179633222689), 2⟩, ⟨6, (607/1680), (38/105), 0, 0, (19813644261/10000000000), (-16000000000000000000000/208043264693312934422229), 2⟩],
   (-337865859006375000000/1572450782703132659437)⟩

theorem checked1 : input1.check 17 strip303Cell1 strip303Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(29/32),
   [(-3/8), (285/256)],
   [⟨6, (101/280), (607/1680), 0, 0, (19806575123/10000000000), (-29875000000000000000000/415938077558179633222689), 2⟩, ⟨6, (607/1680), (38/105), 0, 0, (19813644261/10000000000), (-16000000000000000000000/208043264693312934422229), 2⟩],
   [⟨6, (101/280), (38/105), (1/2), (123956093/250000000), (19813644261/10000000000), (7300000000000000000000/41608652947331200278891), 2⟩],
   (569590000000/859571884851)⟩

theorem checked2 : input2.check 17 strip303Cell2 strip303Box0.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(23/32),
   [(3/2)],
   [⟨7, (101/280), (38/105), (-1/2), (-4408029359/10000000000), (19813644261/10000000000), (7300000000000000000000/41608652947331200278891), 2⟩],
   [⟨7, (101/280), (38/105), 0, (1034240961/10000000000), (19813644261/10000000000), (17800000000000000000000/41608652947331200278891), 3⟩],
   (210882374698350257/214892971212750000)⟩

theorem checked3 : input3.check 17 strip303Cell3 strip303Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip303Box0.domain 17)
  | 0 => some ⟨strip303Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip303Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip303Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip303Cell3, input3.certify checked3⟩
  | _ => none

theorem covers0 : strip303Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip303
