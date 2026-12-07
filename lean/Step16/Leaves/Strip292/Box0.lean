module

public import Step16.CountPlacement.Strip292

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip292

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(63/64),
   [],
   [⟨5, (73/210), (293/840), (-1/2), (-4738660847/10000000000), (2382967897/1250000000), (-56750000000/100084651653), 3⟩],
   [⟨5, (73/210), (39/112), 0, 0, (762246947/400000000), (-5000000000/16674151963), 2⟩, ⟨5, (39/112), (293/840), 0, 0, (2382967897/1250000000), (-30500000000/100084651653), 2⟩],
   (-1669212487532639133355671714583470891753/1818562968437618658620000000000000000000)⟩

theorem checked0 : input0.check 16 strip292Cell0 strip292Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(63/64),
   [(-1/4), (5411/4096)],
   [⟨5, (73/210), (39/112), 0, 0, (762246947/400000000), (-5000000000/16674151963), 2⟩, ⟨5, (39/112), (293/840), 0, 0, (2382967897/1250000000), (-30500000000/100084651653), 2⟩],
   [⟨5, (73/210), (293/840), (1/2), (2532089651/5000000000), (2382967897/1250000000), (-4250000000/100084651653), 2⟩],
   (-30368955963028221491886297/50010481632034513112050000)⟩

theorem checked1 : input1.check 16 strip292Cell1 strip292Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip292Box0.domain 16)
  | 0 => some ⟨strip292Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip292Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip292Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip292
