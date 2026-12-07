module

public import Step15.CountPlacement.Strip398

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip398

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(29/32),
   [],
   [⟨7, (199/420), (19/40), (-1/2), (-5048525981/10000000000), (9670347719/5000000000), (-781250000000000000000/2417586929251294486027), 2⟩],
   [⟨7, (199/420), (797/1680), 0, 0, (9669763773/5000000000), (-406250000000000000000/6768834640269895850923), 2⟩, ⟨7, (797/1680), (19/40), 0, 0, (9670347719/5000000000), (-156250000000000000000/2417586929251294486027), 2⟩],
   (-16194493584239939020832393989522625733/96384790269162337192250000000000000000)⟩

theorem checked0 : input0.check 15 strip398Cell0 strip398Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(29/32),
   [],
   [⟨7, (199/420), (797/1680), 0, 0, (9669763773/5000000000), (-406250000000000000000/6768834640269895850923), 2⟩, ⟨7, (797/1680), (19/40), 0, 0, (9670347719/5000000000), (-156250000000000000000/2417586929251294486027), 2⟩],
   [⟨7, (199/420), (19/40), (1/2), (2498086281/5000000000), (9670347719/5000000000), (39062500000000000000/201465577478003468547), 2⟩],
   (210217784891408981379/439186245469166000000)⟩

theorem checked1 : input1.check 15 strip398Cell1 strip398Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip398Box0.domain 15)
  | 0 => some ⟨strip398Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip398Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip398Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step15.Leaves.Strip398
