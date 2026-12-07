module

public import Eighteen.CountPlacement.Strip292

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Eighteen.Leaves.Strip292

open Sharp.Eighteen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(59/64),
   [],
   [⟨6, (73/210), (293/840), (-1/2), (-2493632321/5000000000), (2527519139/1250000000), (-54500000000000000000000/141541071753049893052569), 3⟩],
   [⟨6, (73/210), (39/112), 0, 0, (20212124443/10000000000), (-3125000000000000000000/23580811847142980888199), 2⟩, ⟨6, (39/112), (293/840), 0, 0, (2527519139/1250000000), (-6500000000000000000000/47180357251016631017523), 2⟩],
   (-16512725810871385088221568382386236011/38967472567373456498125000000000000000)⟩

theorem checked0 : input0.check 18 strip292Cell0 strip292Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(59/64),
   [],
   [⟨6, (73/210), (39/112), 0, 0, (20212124443/10000000000), (-3125000000000000000000/23580811847142980888199), 2⟩, ⟨6, (39/112), (293/840), 0, 0, (2527519139/1250000000), (-6500000000000000000000/47180357251016631017523), 2⟩],
   [⟨6, (73/210), (293/840), (1/4), (2430165559/10000000000), (2527519139/1250000000), (-2000000000000000000000/141541071753049893052569), 2⟩],
   (-778025332792968750/62347956107797530397)⟩

theorem checked1 : input1.check 18 strip292Cell1 strip292Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(59/64),
   [0],
   [⟨6, (73/210), (293/840), (1/4), (2430165559/10000000000), (2527519139/1250000000), (-2000000000000000000000/141541071753049893052569), 2⟩],
   [⟨6, (73/210), (293/840), (1/2), (198375663/400000000), (2527519139/1250000000), (96875000000000000000/884631698642385871331), 2⟩],
   (21363772500000/47626190652851)⟩

theorem checked2 : input2.check 18 strip292Cell2 strip292Box0.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(3/4),
   [(3/2)],
   [⟨7, (73/210), (293/840), (-1/2), (-914142347/2000000000), (2527519139/1250000000), (96875000000000000000/884631698642385871331), 2⟩],
   [⟨7, (73/210), (293/840), 0, (81199719/1000000000), (2527519139/1250000000), (315625000000000000000/884631698642385871331), 3⟩],
   (48119819928595728327/47626190652851000000)⟩

theorem checked3 : input3.check 18 strip292Cell3 strip292Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip292Box0.domain 18)
  | 0 => some ⟨strip292Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip292Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip292Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip292Cell3, input3.certify checked3⟩
  | _ => none

theorem covers0 : strip292Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Eighteen.Leaves.Strip292
