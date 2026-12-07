module

public import Step15.CountPlacement.Strip237

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip237

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(7/8),
   [1],
   [⟨4, (79/280), (17/60), (-3/4), (-3426059627/5000000000), (4363078997/2500000000), (-10000000000000000000000/17452315985603729308477), 3⟩],
   [⟨4, (79/280), (17/60), (-1/2), (-4616887149/10000000000), (4363078997/2500000000), (-7500000000000000000000/17452315985603729308477), 3⟩],
   (-1330592339984750418919167878647190973/1033052672673224350000000000000000000)⟩

theorem checked0 : input0.check 15 strip237Cell0 strip237Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(7/8),
   [1],
   [⟨4, (79/280), (17/60), (-1/2), (-4616887149/10000000000), (4363078997/2500000000), (-7500000000000000000000/17452315985603729308477), 3⟩],
   [⟨4, (79/280), (17/60), (-3/8), (-860917219/2500000000), (4363078997/2500000000), (-6250000000000000000000/17452315985603729308477), 3⟩],
   (-53890560562500000/49829599505414351)⟩

theorem checked1 : input1.check 15 strip237Cell1 strip237Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨4, (79/280), (17/60), (-3/8), (-860917219/2500000000), (4363078997/2500000000), (-6250000000000000000000/17452315985603729308477), 3⟩],
   [⟨4, (79/280), (17/60), (-1/4), (-2239981737/10000000000), (4363078997/2500000000), (-5000000000000000000000/17452315985603729308477), 2⟩],
   (-750201371578125000/847103191592043967)⟩

theorem checked2 : input2.check 15 strip237Cell2 strip237Box0.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨4, (79/280), (17/60), (-1/4), (-2239981737/10000000000), (4363078997/2500000000), (-5000000000000000000000/17452315985603729308477), 2⟩],
   [⟨4, (79/280), (17/60), 0, (117996277/5000000000), (4363078997/2500000000), (-2500000000000000000000/17452315985603729308477), 2⟩],
   (-65323845135732299358561/96811793324805024800000)⟩

theorem checked3 : input3.check 15 strip237Cell3 strip237Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip237Box0.domain 15)
  | 0 => some ⟨strip237Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip237Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip237Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip237Cell3, input3.certify checked3⟩
  | _ => none

theorem covers0 : strip237Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step15.Leaves.Strip237
