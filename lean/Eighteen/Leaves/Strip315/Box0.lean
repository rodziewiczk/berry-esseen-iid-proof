module

public import Eighteen.CountPlacement.Strip315

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Eighteen.Leaves.Strip315

open Sharp.Eighteen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(67/64),
   [],
   [⟨6, (3/8), (631/1680), 0, 0, (20546099859/10000000000), (-125000000000000000000/337611969438889142949), 2⟩, ⟨6, (631/1680), (79/210), 0, 0, (10276285361/5000000000), (-375000000000000000000/999083298962512240057), 2⟩],
   [⟨6, (3/8), (79/210), (1/2), (5086886787/10000000000), (10276285361/5000000000), (-1187500000000000000000/8991749690662610160513), 2⟩],
   (-1631976585401334852840555535671839/4045038324333447070312500000000000)⟩

theorem checked0 : input0.check 18 strip315Cell0 strip315Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(27/32),
   [],
   [⟨7, (3/8), (79/210), (-1/2), (-631801953/1250000000), (10276285361/5000000000), (-1187500000000000000000/8991749690662610160513), 2⟩],
   [⟨7, (3/8), (79/210), 0, (7725449/1000000000), (10276285361/5000000000), (200000000000000000000/1798349938504176967371), 2⟩],
   (3191600000/7261843773)⟩

theorem checked1 : input1.check 18 strip315Cell1 strip315Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(27/32),
   [],
   [⟨7, (3/8), (79/210), 0, (7725449/1000000000), (10276285361/5000000000), (200000000000000000000/1798349938504176967371), 2⟩],
   [⟨7, (3/8), (79/210), (1/2), (633329663/1250000000), (10276285361/5000000000), (12500000000000000000/35261763500081901321), 3⟩],
   (780163072443651841/907730471625000000)⟩

theorem checked2 : input2.check 18 strip315Cell2 strip315Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip315Box0.domain 18)
  | 0 => some ⟨strip315Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip315Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip315Cell2, input2.certify checked2⟩
  | _ => none

theorem covers0 : strip315Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Eighteen.Leaves.Strip315
