module

public import Step16.CountPlacement.Strip243

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip243

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(63/64),
   [],
   [⟨4, (81/280), (61/210), (-1/2), (-2168841993/5000000000), (18159285151/10000000000), (-60250000000/95336247027), 3⟩],
   [⟨4, (81/280), (61/210), 0, (259383433/10000000000), (18159285151/10000000000), (-2000000000/5608014531), 3⟩],
   (-8869161334961017526959271291768841/7872025881184306337500000000000000)⟩

theorem checked0 : input0.check 16 strip243Cell0 strip243Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(63/64),
   [],
   [⟨4, (81/280), (61/210), 0, (259383433/10000000000), (18159285151/10000000000), (-2000000000/5608014531), 3⟩],
   [⟨4, (81/280), (61/210), (1/8), (1490728779/10000000000), (18159285151/10000000000), (-27437500000/95336247027), 2⟩],
   (-47538506365280000000/51010727710074305067)⟩

theorem checked1 : input1.check 16 strip243Cell1 strip243Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(63/64),
   [],
   [⟨4, (81/280), (61/210), (1/8), (1490728779/10000000000), (18159285151/10000000000), (-27437500000/95336247027), 2⟩],
   [⟨4, (81/280), (61/210), (3/16), (2115977047/10000000000), (18159285151/10000000000), (-24156250000/95336247027), 2⟩],
   (-127881441729177500000/153032183130222915201)⟩

theorem checked2 : input2.check 16 strip243Cell2 strip243Box0.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(49/64),
   [(5/4)],
   [⟨5, (81/280), (61/210), (-13/16), (-7833953537/10000000000), (18159285151/10000000000), (-24156250000/95336247027), 2⟩],
   [⟨5, (81/280), (61/210), (-3/4), (-898538101/1250000000), (18159285151/10000000000), (-20875000000/95336247027), 2⟩],
   (-110829660846152500000/153032183130222915201)⟩

theorem checked3 : input3.check 16 strip243Cell3 strip243Box0.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(49/64),
   [1],
   [⟨5, (81/280), (61/210), (-3/4), (-898538101/1250000000), (18159285151/10000000000), (-20875000000/95336247027), 2⟩],
   [⟨5, (81/280), (61/210), (-1/2), (-4564333587/10000000000), (18159285151/10000000000), (-7750000000/95336247027), 2⟩],
   (-43383296163813880513485169/63763409637592881333750000)⟩

theorem checked4 : input4.check 16 strip243Cell4 strip243Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip243Box0.domain 16)
  | 0 => some ⟨strip243Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip243Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip243Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip243Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip243Cell4, input4.certify checked4⟩
  | _ => none

theorem covers0 : strip243Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip243
