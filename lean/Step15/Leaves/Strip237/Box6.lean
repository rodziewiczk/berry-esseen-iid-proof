module

public import Step15.CountPlacement.Strip237

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip237

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input40 : CountLeafInput :=
  ⟨(43/64),
   [1],
   [⟨5, (79/280), (17/60), (-5/8), (-534484459/1000000000), (4363078997/2500000000), (9765625000000000000/136346218667822022057), 2⟩],
   [⟨5, (79/280), (17/60), (-1/2), (-972272669/2500000000), (4363078997/2500000000), (19531250000000000000/136346218667822022057), 2⟩],
   (176750000000/301528484983)⟩

theorem checked40 : input40.check 15 strip237Cell40 strip237Box6.domain := by decide +kernel

def input41 : CountLeafInput :=
  ⟨(43/64),
   [(7/4)],
   [⟨5, (79/280), (17/60), (-1/2), (-972272669/2500000000), (4363078997/2500000000), (19531250000000000000/136346218667822022057), 2⟩],
   [⟨5, (79/280), (17/60), 0, (213511949/1250000000), (4363078997/2500000000), (19531250000000000000/45448739555940674019), 3⟩],
   (604057331585223943/376910606228750000)⟩

theorem checked41 : input41.check 15 strip237Cell41 strip237Box6.domain := by decide +kernel

def lookup6 : ℕ → Option (CertifiedRectangle strip237Box6.domain 15)
  | 40 => some ⟨strip237Cell40, input40.certify checked40⟩
  | 41 => some ⟨strip237Cell41, input41.certify checked41⟩
  | _ => none

theorem covers6 : strip237Box6.checkLeaves lookup6 := by decide +kernel

end Sharp.Step15.Leaves.Strip237
