module

public import Step16.CountPlacement.Strip292

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip292

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input5 : CountLeafInput :=
  ⟨(49/64),
   [],
   [⟨6, (73/210), (293/840), (-1/2), (-4815995783/10000000000), (2382967897/1250000000), (-4250000000/100084651653), 2⟩],
   [⟨6, (73/210), (293/840), 0, (90020833/2000000000), (2382967897/1250000000), (44000000000000000000000/200169303348050042325837), 3⟩],
   (38538570000000/47626190652851)⟩

theorem checked5 : input5.check 16 strip292Cell5 strip292Box2.domain := by decide +kernel

def input6 : CountLeafInput :=
  ⟨(49/64),
   [],
   [⟨6, (73/210), (293/840), 0, (90020833/2000000000), (2382967897/1250000000), (44000000000000000000000/200169303348050042325837), 3⟩],
   [⟨6, (73/210), (293/840), (1/2), (33828841/62500000), (2382967897/1250000000), (96500000000000000000000/200169303348050042325837), 3⟩],
   (366238706659548642297/381009525222808000000)⟩

theorem checked6 : input6.check 16 strip292Cell6 strip292Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip292Box2.domain 16)
  | 5 => some ⟨strip292Cell5, input5.certify checked5⟩
  | 6 => some ⟨strip292Cell6, input6.certify checked6⟩
  | _ => none

theorem covers2 : strip292Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Step16.Leaves.Strip292
