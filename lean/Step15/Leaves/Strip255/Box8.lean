module

public import Step15.CountPlacement.Strip255

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip255

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input47 : CountLeafInput :=
  ⟨(47/64),
   [],
   [⟨5, (17/56), (32/105), (-1/2), (-1137945823/2500000000), (17827594601/10000000000), (-1250000000000000000000/31198290546048720770067), 2⟩],
   [⟨5, (17/56), (32/105), 0, (786702453/10000000000), (17827594601/10000000000), (312500000000000000000/1299928773034770707913), 3⟩],
   (2792650000000/3048472386921)⟩

theorem checked47 : input47.check 15 strip255Cell47 strip255Box8.domain := by decide +kernel

def input48 : CountLeafInput :=
  ⟨(47/64),
   [],
   [⟨5, (17/56), (32/105), 0, (786702453/10000000000), (17827594601/10000000000), (312500000000000000000/1299928773034770707913), 3⟩],
   [⟨5, (17/56), (32/105), (1/2), (115377099/200000000), (17827594601/10000000000), (2031250000000000000000/3899786319104312123739), 4⟩],
   (20973197165319930251/14656117244812500000)⟩

theorem checked48 : input48.check 15 strip255Cell48 strip255Box8.domain := by decide +kernel

def lookup8 : ℕ → Option (CertifiedRectangle strip255Box8.domain 15)
  | 47 => some ⟨strip255Cell47, input47.certify checked47⟩
  | 48 => some ⟨strip255Cell48, input48.certify checked48⟩
  | _ => none

theorem covers8 : strip255Box8.checkLeaves lookup8 := by decide +kernel

end Sharp.Step15.Leaves.Strip255
