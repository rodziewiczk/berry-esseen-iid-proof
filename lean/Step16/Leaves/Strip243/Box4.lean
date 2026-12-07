module

public import Step16.CountPlacement.Strip243

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip243

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input25 : CountLeafInput :=
  ⟨(49/64),
   [],
   [⟨5, (81/280), (61/210), (-1/4), (-1910878357/10000000000), (18159285151/10000000000), (2687500000000000000000/47668123524011917030881), 2⟩],
   [⟨5, (81/280), (61/210), 0, (36029177/500000000), (18159285151/10000000000), (9250000000000000000000/47668123524011917030881), 2⟩],
   (58087120000000/73088510539167)⟩

theorem checked25 : input25.check 16 strip243Cell25 strip243Box4.domain := by decide +kernel

def input26 : CountLeafInput :=
  ⟨(49/64),
   [],
   [⟨5, (81/280), (61/210), 0, (36029177/500000000), (18159285151/10000000000), (9250000000000000000000/47668123524011917030881), 2⟩],
   [⟨5, (81/280), (61/210), (1/2), (5723176057/10000000000), (18159285151/10000000000), (22375000000000000000000/47668123524011917030881), 3⟩],
   (948653560755475652/634448876208046875)⟩

theorem checked26 : input26.check 16 strip243Cell26 strip243Box4.domain := by decide +kernel

def lookup4 : ℕ → Option (CertifiedRectangle strip243Box4.domain 16)
  | 25 => some ⟨strip243Cell25, input25.certify checked25⟩
  | 26 => some ⟨strip243Cell26, input26.certify checked26⟩
  | _ => none

theorem covers4 : strip243Box4.checkLeaves lookup4 := by decide +kernel

end Sharp.Step16.Leaves.Strip243
