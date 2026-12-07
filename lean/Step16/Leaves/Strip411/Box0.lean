module

public import Step16.CountPlacement.Strip411

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip411

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(55/64),
   [1],
   [⟨8, (137/280), (103/210), (-1/2), (-5007577723/10000000000), (19996371553/10000000000), (-2281250000/13122618831), 2⟩],
   [⟨8, (137/280), (103/210), 0, (71399321/10000000000), (19996371553/10000000000), (32000000000000000000000/419923802676104980950669), 2⟩],
   (26809440000000/97932507749219)⟩

theorem checked0 : input0.check 16 strip411Cell0 strip411Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(55/64),
   [0],
   [⟨8, (137/280), (103/210), 0, (71399321/10000000000), (19996371553/10000000000), (32000000000000000000000/419923802676104980950669), 2⟩],
   [⟨8, (137/280), (103/210), (1/2), (2525610203/5000000000), (19996371553/10000000000), (137000000000000000000000/419923802676104980950669), 3⟩],
   (99314960077382420637/244831269373047500000)⟩

theorem checked1 : input1.check 16 strip411Cell1 strip411Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip411Box0.domain 16)
  | 0 => some ⟨strip411Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip411Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip411Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip411
