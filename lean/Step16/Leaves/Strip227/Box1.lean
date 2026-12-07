module

public import Step16.CountPlacement.Strip227

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip227

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input12 : CountLeafInput :=
  ⟨(29/32),
   [],
   [⟨4, (227/840), (19/70), (-1/2), (-36071201/80000000), (17787865619/10000000000), (-3687500000/7782191207), 3⟩],
   [⟨4, (227/840), (19/70), 0, (138454089/5000000000), (17787865619/10000000000), (-1500000000/7782191207), 2⟩],
   (-134714034467517275263832954638257647441/200652695968463428905078125000000000000)⟩

theorem checked12 : input12.check 16 strip227Cell12 strip227Box1.domain := by decide +kernel

def input13 : CountLeafInput :=
  ⟨(29/32),
   [],
   [⟨4, (227/840), (19/70), 0, (138454089/5000000000), (17787865619/10000000000), (-1500000000/7782191207), 2⟩],
   [⟨4, (227/840), (19/70), (1/4), (2788130081/10000000000), (17787865619/10000000000), (-406250000/7782191207), 2⟩],
   (-78812732658800000000/513670901679266377997)⟩

theorem checked13 : input13.check 16 strip227Cell13 strip227Box1.domain := by decide +kernel

def input14 : CountLeafInput :=
  ⟨(29/32),
   [0],
   [⟨4, (227/840), (19/70), (1/4), (2788130081/10000000000), (17787865619/10000000000), (-406250000/7782191207), 2⟩],
   [⟨4, (227/840), (19/70), (1/2), (5317813587/10000000000), (17787865619/10000000000), (2200000000000000000000/24903011868006225752967), 2⟩],
   (136386698670443378619/386215970850315625000)⟩

theorem checked14 : input14.check 16 strip227Cell14 strip227Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip227Box1.domain 16)
  | 12 => some ⟨strip227Cell12, input12.certify checked12⟩
  | 13 => some ⟨strip227Cell13, input13.certify checked13⟩
  | 14 => some ⟨strip227Cell14, input14.certify checked14⟩
  | _ => none

theorem covers1 : strip227Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step16.Leaves.Strip227
