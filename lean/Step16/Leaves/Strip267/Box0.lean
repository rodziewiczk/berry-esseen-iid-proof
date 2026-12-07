module

public import Step16.CountPlacement.Strip267

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip267

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(55/64),
   [1],
   [⟨5, (89/280), (67/210), (-3/4), (-3612102319/5000000000), (18644301471/10000000000), (-44875000000/97882582707), 3⟩],
   [⟨5, (89/280), (67/210), (-1/2), (-1218756093/2500000000), (18644301471/10000000000), (-31750000000/97882582707), 2⟩],
   (-10035221401277988831323215341818916051/10156301179647262192703125000000000000)⟩

theorem checked0 : input0.check 16 strip267Cell0 strip267Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(55/64),
   [],
   [⟨5, (89/280), (67/210), (-1/2), (-1218756093/2500000000), (18644301471/10000000000), (-31750000000/97882582707), 2⟩],
   [⟨5, (89/280), (67/210), 0, (95135413/10000000000), (18644301471/10000000000), (-5500000000/97882582707), 2⟩],
   (-2532172217117678862758493/4062520471858904877081250)⟩

theorem checked1 : input1.check 16 strip267Cell1 strip267Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip267Box0.domain 16)
  | 0 => some ⟨strip267Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip267Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip267Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip267
