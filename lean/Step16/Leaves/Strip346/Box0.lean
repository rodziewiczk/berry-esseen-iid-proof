module

public import Step16.CountPlacement.Strip346

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip346

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(65/64),
   [],
   [⟨6, (173/420), (277/672), 0, 0, (19689248969/10000000000), (-15625000000/51684278541), 2⟩, ⟨6, (277/672), (33/80), 0, 0, (4922842167/2500000000), (-750000000/2461421083), 2⟩, ⟨6, (33/80), (1387/3360), 0, 0, (9846740471/5000000000), (-6350000000/20678154987), 2⟩, ⟨6, (1387/3360), (347/840), 0, 0, (3939117159/2000000000), (-250000000/807826761), 2⟩],
   [⟨6, (173/420), (347/840), (1/2), (2508523759/5000000000), (3939117159/2000000000), (-44921875/807826761), 2⟩],
   (-1406896716002471047813975754912584533/9953491027039304216875000000000000000)⟩

theorem checked0 : input0.check 16 strip346Cell0 strip346Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(51/64),
   [],
   [⟨7, (173/420), (347/840), (-1/2), (-498585251/1000000000), (3939117159/2000000000), (-44921875/807826761), 2⟩],
   [⟨7, (173/420), (347/840), 0, (216254757/10000000000), (3939117159/2000000000), (82000000000000000000000/413607301716103401825429), 2⟩],
   (7205037000000/10515630041813)⟩

theorem checked1 : input1.check 16 strip346Cell1 strip346Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(51/64),
   [],
   [⟨7, (173/420), (347/840), 0, (216254757/10000000000), (3939117159/2000000000), (82000000000000000000000/413607301716103401825429), 2⟩],
   [⟨7, (173/420), (347/840), (1/2), (5155044583/10000000000), (3939117159/2000000000), (187000000000000000000000/413607301716103401825429), 3⟩],
   (29581015865885611533/40444730930050000000)⟩

theorem checked2 : input2.check 16 strip346Cell2 strip346Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip346Box0.domain 16)
  | 0 => some ⟨strip346Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip346Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip346Cell2, input2.certify checked2⟩
  | _ => none

theorem covers0 : strip346Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip346
