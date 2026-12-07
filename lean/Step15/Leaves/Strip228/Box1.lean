module

public import Step15.CountPlacement.Strip228

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip228

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input3 : CountLeafInput :=
  ⟨(53/64),
   [(5/4)],
   [⟨4, (19/70), (229/840), (-3/4), (-692646099/1000000000), (17246647609/10000000000), (-3671875000000000000000/7545408328082134060971), 3⟩],
   [⟨4, (19/70), (229/840), (-1/2), (-4593835223/10000000000), (17246647609/10000000000), (-859375000000000000000/2515136109360711353657), 2⟩],
   (-190936916083074348267957253691601/184154570650700519500000000000000)⟩

theorem checked3 : input3.check 15 strip228Cell3 strip228Box1.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(53/64),
   [1],
   [⟨4, (19/70), (229/840), (-1/2), (-4593835223/10000000000), (17246647609/10000000000), (-859375000000000000000/2515136109360711353657), 2⟩],
   [⟨4, (19/70), (229/840), (-3/8), (-676071481/2000000000), (17246647609/10000000000), (-2031250000000000000000/7545408328082134060971), 2⟩],
   (-5970980562011718750/6997873684726619741)⟩

theorem checked4 : input4.check 15 strip228Cell4 strip228Box1.domain := by decide +kernel

def input5 : CountLeafInput :=
  ⟨(53/64),
   [],
   [⟨4, (19/70), (229/840), (-3/8), (-676071481/2000000000), (17246647609/10000000000), (-2031250000000000000000/7545408328082134060971), 2⟩],
   [⟨4, (19/70), (229/840), (-1/4), (-267872643/1250000000), (17246647609/10000000000), (-78125000000000000000/397126754109586003209), 2⟩],
   (-1966710553528061773140513/2799149473890647896400000)⟩

theorem checked5 : input5.check 15 strip228Cell5 strip228Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip228Box1.domain 15)
  | 3 => some ⟨strip228Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip228Cell4, input4.certify checked4⟩
  | 5 => some ⟨strip228Cell5, input5.certify checked5⟩
  | _ => none

theorem covers1 : strip228Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step15.Leaves.Strip228
