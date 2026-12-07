module

public import Step16.CountPlacement.Strip243

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip243

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input12 : CountLeafInput :=
  ⟨(49/64),
   [(5/4)],
   [⟨5, (81/280), (61/210), (-3/4), (-898538101/1250000000), (18159285151/10000000000), (-20875000000/95336247027), 2⟩],
   [⟨5, (81/280), (61/210), (-1/2), (-4564333587/10000000000), (18159285151/10000000000), (-7750000000/95336247027), 2⟩],
   (-2756722238213518173956093829460491459/11233852710838500099687500000000000000)⟩

theorem checked12 : input12.check 16 strip243Cell12 strip243Box2.domain := by decide +kernel

def input13 : CountLeafInput :=
  ⟨(49/64),
   [1],
   [⟨5, (81/280), (61/210), (-1/2), (-4564333587/10000000000), (18159285151/10000000000), (-7750000000/95336247027), 2⟩],
   [⟨5, (81/280), (61/210), (-1/4), (-1910878357/10000000000), (18159285151/10000000000), (2687500000000000000000/47668123524011917030881), 2⟩],
   (18990020000000/73088510539167)⟩

theorem checked13 : input13.check 16 strip243Cell13 strip243Box2.domain := by decide +kernel

def input14 : CountLeafInput :=
  ⟨(49/64),
   [],
   [⟨5, (81/280), (61/210), (-1/4), (-1910878357/10000000000), (18159285151/10000000000), (2687500000000000000000/47668123524011917030881), 2⟩],
   [⟨5, (81/280), (61/210), 0, (36029177/500000000), (18159285151/10000000000), (9250000000000000000000/47668123524011917030881), 2⟩],
   (1817278263976197533/5075591009664375000)⟩

theorem checked14 : input14.check 16 strip243Cell14 strip243Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip243Box2.domain 16)
  | 12 => some ⟨strip243Cell12, input12.certify checked12⟩
  | 13 => some ⟨strip243Cell13, input13.certify checked13⟩
  | 14 => some ⟨strip243Cell14, input14.certify checked14⟩
  | _ => none

theorem covers2 : strip243Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Step16.Leaves.Strip243
