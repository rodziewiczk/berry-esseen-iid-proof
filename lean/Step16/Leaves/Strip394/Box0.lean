module

public import Step16.CountPlacement.Strip394

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip394

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨1,
   [],
   [⟨7, (197/420), (263/560), 0, 0, (9981551861/5000000000), (-900000000/3493543151), 2⟩, ⟨7, (263/560), (79/168), 0, 0, (9982268861/5000000000), (-2750000000/10481382303), 2⟩],
   [⟨7, (197/420), (79/168), (1/2), (5064481731/10000000000), (9982268861/5000000000), (-125000000/10481382303), 2⟩],
   (-1449260022965070289931612428261570387137/193915015685989904233160000000000000000000)⟩

theorem checked0 : input0.check 16 strip394Cell0 strip394Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(51/64),
   [1],
   [⟨8, (197/420), (79/168), (-1/2), (-980819469/2000000000), (9982268861/5000000000), (-125000000/10481382303), 2⟩],
   [⟨8, (197/420), (79/168), 0, (4603851/156250000), (9982268861/5000000000), (100000000000000000000000/419255292204104813823051), 3⟩],
   (21418130356831930239/43846743013004800000)⟩

theorem checked1 : input1.check 16 strip394Cell1 strip394Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip394Box0.domain 16)
  | 0 => some ⟨strip394Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip394Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip394Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip394
