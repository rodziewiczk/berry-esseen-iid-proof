module

public import Step15.CountPlacement.Strip248

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip248

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(15/16),
   [],
   [⟨4, (31/105), (83/280), (-1/2), (-2281515031/5000000000), (17687227319/10000000000), (-8281250000000000000000/15476323902525631271343), 3⟩],
   [⟨4, (31/105), (83/280), 0, (158627031/10000000000), (17687227319/10000000000), (-3906250000000000000000/15476323902525631271343), 2⟩],
   (-792758790703829167554206559632879439/1074998667117212188000000000000000000)⟩

theorem checked0 : input0.check 15 strip248Cell0 strip248Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(15/16),
   [],
   [⟨4, (31/105), (83/280), 0, (158627031/10000000000), (17687227319/10000000000), (-3906250000000000000000/15476323902525631271343), 2⟩],
   [⟨4, (31/105), (83/280), (1/16), (779289297/10000000000), (17687227319/10000000000), (-3359375000000000000000/15476323902525631271343), 2⟩],
   (-728977631689453125/1074998667117212188)⟩

theorem checked1 : input1.check 15 strip248Cell1 strip248Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(15/16),
   [],
   [⟨4, (31/105), (71/240), (1/16), (437416919/5000000000), (3535386589/2000000000), (-187500000000000000000/883846647146493260161), 2⟩],
   [⟨4, (31/105), (71/240), (1/8), (93827947/625000000), (3535386589/2000000000), (-156250000000000000000/883846647146493260161), 2⟩],
   (-1156790399040820087746579/1718923844188414604600000)⟩

theorem checked2 : input2.check 15 strip248Cell2 strip248Box0.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(15/16),
   [],
   [⟨4, (71/240), (83/280), (1/16), (218314277/2500000000), (17687227319/10000000000), (-3359375000000000000000/15476323902525631271343), 2⟩],
   [⟨4, (71/240), (83/280), (1/8), (1499472641/10000000000), (17687227319/10000000000), (-937500000000000000000/5158774634175210423781), 2⟩],
   (-362860550831715325293/540662472618345057500)⟩

theorem checked3 : input3.check 15 strip248Cell3 strip248Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip248Box0.domain 15)
  | 0 => some ⟨strip248Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip248Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip248Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip248Cell3, input3.certify checked3⟩
  | _ => none

theorem covers0 : strip248Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step15.Leaves.Strip248
