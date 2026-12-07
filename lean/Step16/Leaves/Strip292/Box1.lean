module

public import Step16.CountPlacement.Strip292

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip292

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input2 : CountLeafInput :=
  ⟨(63/64),
   [0, (7343/4096)],
   [⟨5, (73/210), (293/840), (3/16), (1854976849/10000000000), (2382967897/1250000000), (-20656250000/100084651653), 2⟩],
   [⟨5, (73/210), (293/840), (1/4), (155681747/625000000), (2382967897/1250000000), (-17375000000/100084651653), 2⟩],
   (-17654947086006385463248087472443503/33184686827937866876000000000000000)⟩

theorem checked2 : input2.check 16 strip292Cell2 strip292Box1.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(49/64),
   [1],
   [⟨6, (73/210), (293/840), (-3/4), (-7450154001/10000000000), (2382967897/1250000000), (-17375000000/100084651653), 2⟩],
   [⟨6, (73/210), (293/840), (-1/2), (-4815995783/10000000000), (2382967897/1250000000), (-4250000000/100084651653), 2⟩],
   (-879324232007812500/8296171706984466719)⟩

theorem checked3 : input3.check 16 strip292Cell3 strip292Box1.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(49/64),
   [],
   [⟨6, (73/210), (293/840), (-1/2), (-4815995783/10000000000), (2382967897/1250000000), (-4250000000/100084651653), 2⟩],
   [⟨6, (73/210), (293/840), 0, (90020833/2000000000), (2382967897/1250000000), (44000000000000000000000/200169303348050042325837), 3⟩],
   (39473339947670022597/119065476632127500000)⟩

theorem checked4 : input4.check 16 strip292Cell4 strip292Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip292Box1.domain 16)
  | 2 => some ⟨strip292Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip292Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip292Cell4, input4.certify checked4⟩
  | _ => none

theorem covers1 : strip292Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step16.Leaves.Strip292
