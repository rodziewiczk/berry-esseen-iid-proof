module

public import Step15.CountPlacement.Strip228

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip228

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(53/64),
   [(5/4)],
   [⟨4, (19/70), (229/840), (-3/4), (-692646099/1000000000), (17246647609/10000000000), (-3671875000000000000000/7545408328082134060971), 3⟩],
   [⟨4, (19/70), (229/840), (-1/2), (-4593835223/10000000000), (17246647609/10000000000), (-859375000000000000000/2515136109360711353657), 2⟩],
   (-2216251208733886719369205895377539/2139193207964724345458984375000000)⟩

theorem checked0 : input0.check 15 strip228Cell0 strip228Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(53/64),
   [1],
   [⟨4, (19/70), (229/840), (-1/2), (-4593835223/10000000000), (17246647609/10000000000), (-859375000000000000000/2515136109360711353657), 2⟩],
   [⟨4, (19/70), (229/840), (-3/8), (-676071481/2000000000), (17246647609/10000000000), (-2031250000000000000000/7545408328082134060971), 2⟩],
   (-14927451405029296875/17524270759647021838)⟩

theorem checked1 : input1.check 15 strip228Cell1 strip228Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(53/64),
   [],
   [⟨4, (19/70), (229/840), (-3/8), (-676071481/2000000000), (17246647609/10000000000), (-2031250000000000000000/7545408328082134060971), 2⟩],
   [⟨4, (19/70), (229/840), (-1/4), (-267872643/1250000000), (17246647609/10000000000), (-78125000000000000000/397126754109586003209), 2⟩],
   (-1966710553528061773140513/2803883321543523494080000)⟩

theorem checked2 : input2.check 15 strip228Cell2 strip228Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip228Box0.domain 15)
  | 0 => some ⟨strip228Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip228Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip228Cell2, input2.certify checked2⟩
  | _ => none

theorem covers0 : strip228Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step15.Leaves.Strip228
