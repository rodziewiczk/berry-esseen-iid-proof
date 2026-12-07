module

public import Step15.CountPlacement.Strip292

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip292

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(19/16),
   [0],
   [⟨4, (73/210), (293/840), (1/4), (815998551/2500000000), (18458389959/10000000000), (-68750000000000000000000/129208729687665964610057), 3⟩],
   [⟨4, (73/210), (293/840), (1/2), (741748723/1250000000), (18458389959/10000000000), (-51250000000000000000000/129208729687665964610057), 3⟩],
   (-32057839480385643870390101020990530177/28151461822181241049250000000000000000)⟩

theorem checked0 : input0.check 15 strip292Cell0 strip292Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(29/32),
   [],
   [⟨5, (73/210), (293/840), (-1/2), (-4943788591/10000000000), (18458389959/10000000000), (-51250000000000000000000/129208729687665964610057), 3⟩],
   [⟨5, (73/210), (39/112), 0, 0, (18451060821/10000000000), (-7812500000000000000000/64578712864823757654341), 2⟩, ⟨5, (39/112), (293/840), 0, 0, (18458389959/10000000000), (-16250000000000000000000/129208729687665964610057), 2⟩],
   (-10603262701425098658768927/18016935566195994271520000)⟩

theorem checked1 : input1.check 15 strip292Cell1 strip292Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip292Box0.domain 15)
  | 0 => some ⟨strip292Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip292Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip292Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step15.Leaves.Strip292
