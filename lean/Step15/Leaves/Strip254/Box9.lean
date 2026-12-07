module

public import Step15.CountPlacement.Strip254

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip254

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input98 : CountLeafInput :=
  ⟨(47/64),
   [(3/2)],
   [⟨5, (127/420), (17/56), (-1/2), (-4525054729/10000000000), (8903984003/5000000000), (-3750000000000000000000/124655776020239132748583), 2⟩],
   [⟨5, (127/420), (17/56), (-1/4), (-1827193409/10000000000), (8903984003/5000000000), (52452087402343750/475524048032311257), 2⟩],
   (4188975000000/9494786779883)⟩

theorem checked98 : input98.check 15 strip254Cell98 strip254Box9.domain := by decide +kernel

def input99 : CountLeafInput :=
  ⟨(47/64),
   [],
   [⟨5, (127/420), (17/56), (-1/4), (-1827193409/10000000000), (8903984003/5000000000), (52452087402343750/475524048032311257), 2⟩],
   [⟨5, (127/420), (17/56), 0, (827154377/10000000000), (8903984003/5000000000), (119209289550781250/475524048032311257), 3⟩],
   (9076112500000/9494786779883)⟩

theorem checked99 : input99.check 15 strip254Cell99 strip254Box9.domain := by decide +kernel

def input100 : CountLeafInput :=
  ⟨(47/64),
   [],
   [⟨5, (127/420), (17/56), 0, (827154377/10000000000), (8903984003/5000000000), (119209289550781250/475524048032311257), 3⟩],
   [⟨5, (127/420), (17/56), (1/2), (116141463/200000000), (8903984003/5000000000), (252723693847656250/475524048032311257), 4⟩],
   (291791958582697432279/189895735597660000000)⟩

theorem checked100 : input100.check 15 strip254Cell100 strip254Box9.domain := by decide +kernel

def lookup9 : ℕ → Option (CertifiedRectangle strip254Box9.domain 15)
  | 98 => some ⟨strip254Cell98, input98.certify checked98⟩
  | 99 => some ⟨strip254Cell99, input99.certify checked99⟩
  | 100 => some ⟨strip254Cell100, input100.certify checked100⟩
  | _ => none

theorem covers9 : strip254Box9.checkLeaves lookup9 := by decide +kernel

end Sharp.Step15.Leaves.Strip254
