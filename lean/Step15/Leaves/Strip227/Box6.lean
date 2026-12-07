module

public import Step15.CountPlacement.Strip227

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip227

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input51 : CountLeafInput :=
  ⟨(5/8),
   [(5/4)],
   [⟨5, (227/840), (13/48), (-25/32), (-3327396471/5000000000), (17211157961/10000000000), (48828125000000000000/537848686306358501013), 2⟩],
   [⟨5, (227/840), (13/48), (-3/4), (-6266035683/10000000000), (17211157961/10000000000), (19531250000000000000/179282895435452833671), 2⟩],
   (55294470000000/123589110672101)⟩

theorem checked51 : input51.check 15 strip227Cell51 strip227Box6.domain := by decide +kernel

def input52 : CountLeafInput :=
  ⟨(5/8),
   [(5/4)],
   [⟨5, (13/48), (19/70), (-25/32), (-1669720501/2500000000), (17223026827/10000000000), (21484375000000000000/251169141237458793741), 2⟩],
   [⟨5, (13/48), (19/70), (-3/4), (-6291296931/10000000000), (17223026827/10000000000), (78125000000000000000/753507423712376381223), 2⟩],
   (43086600000/101098767679)⟩

theorem checked52 : input52.check 15 strip227Cell52 strip227Box6.domain := by decide +kernel

def input53 : CountLeafInput :=
  ⟨(5/8),
   [(5/4)],
   [⟨5, (227/840), (19/70), (-3/4), (-3195456297/5000000000), (17223026827/10000000000), (78125000000000000000/753507423712376381223), 2⟩],
   [⟨5, (227/840), (19/70), (-1/2), (-3318177961/10000000000), (17223026827/10000000000), (62500000000000000000/251169141237458793741), 3⟩],
   (125669250000000/123589110672101)⟩

theorem checked53 : input53.check 15 strip227Cell53 strip227Box6.domain := by decide +kernel

def input54 : CountLeafInput :=
  ⟨(5/8),
   [(3/2)],
   [⟨5, (227/840), (19/70), (-1/2), (-3318177961/10000000000), (17223026827/10000000000), (62500000000000000000/251169141237458793741), 3⟩],
   [⟨5, (227/840), (19/70), 0, (2431406997/10000000000), (17223026827/10000000000), (406250000000000000000/753507423712376381223), 4⟩],
   (254610024219871472439/154486388340126250000)⟩

theorem checked54 : input54.check 15 strip227Cell54 strip227Box6.domain := by decide +kernel

def lookup6 : ℕ → Option (CertifiedRectangle strip227Box6.domain 15)
  | 51 => some ⟨strip227Cell51, input51.certify checked51⟩
  | 52 => some ⟨strip227Cell52, input52.certify checked52⟩
  | 53 => some ⟨strip227Cell53, input53.certify checked53⟩
  | 54 => some ⟨strip227Cell54, input54.certify checked54⟩
  | _ => none

theorem covers6 : strip227Box6.checkLeaves lookup6 := by decide +kernel

end Sharp.Step15.Leaves.Strip227
