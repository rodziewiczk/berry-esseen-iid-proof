module

public import Step15.CountPlacement.Strip365

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip365

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input2 : CountLeafInput :=
  ⟨(25/32),
   [1],
   [⟨7, (73/168), (61/140), (-1/2), (-1228972157/2500000000), (9602096391/5000000000), (-1250000000000000000000/67214674726109839752523), 2⟩],
   [⟨7, (73/168), (61/140), 0, (157359853/5000000000), (9602096391/5000000000), (203125000000000000000/840183434246032952733), 3⟩],
   (26670063689315679717/44760939788750000000)⟩

theorem checked2 : input2.check 15 strip365Cell2 strip365Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip365Box1.domain 15)
  | 2 => some ⟨strip365Cell2, input2.certify checked2⟩
  | _ => none

theorem covers1 : strip365Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step15.Leaves.Strip365
