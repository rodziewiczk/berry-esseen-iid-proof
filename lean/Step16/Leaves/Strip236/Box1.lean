module

public import Step16.CountPlacement.Strip236

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip236

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input7 : CountLeafInput :=
  ⟨(61/64),
   [],
   [⟨4, (59/210), (79/280), 0, (239150581/10000000000), (90008503/50000000), (-9000000000/31502976043), 2⟩],
   [⟨4, (59/210), (79/280), (1/4), (2735786669/10000000000), (90008503/50000000), (-4625000000/31502976043), 2⟩],
   (-13064480494920553407666040571874915991/26603017069635655543750000000000000000)⟩

theorem checked7 : input7.check 16 strip236Cell7 strip236Box1.domain := by decide +kernel

def input8 : CountLeafInput :=
  ⟨(61/64),
   [0],
   [⟨4, (59/210), (79/280), (1/4), (2735786669/10000000000), (90008503/50000000), (-4625000000/31502976043), 2⟩],
   [⟨4, (59/210), (79/280), (1/2), (2641882301/5000000000), (90008503/50000000), (-250000000/31502976043), 2⟩],
   (59842500000/5720396122379)⟩

theorem checked8 : input8.check 16 strip236Cell8 strip236Box1.domain := by decide +kernel

def input9 : CountLeafInput :=
  ⟨(47/64),
   [(3/2)],
   [⟨5, (59/210), (79/280), (-1/2), (-2182738507/5000000000), (90008503/50000000), (-250000000/31502976043), 2⟩],
   [⟨5, (59/210), (79/280), 0, (15981691/156250000), (90008503/50000000), (680000000000000000000/2520238084000630059521), 3⟩],
   (2463892451789542389/7150495152973750000)⟩

theorem checked9 : input9.check 16 strip236Cell9 strip236Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip236Box1.domain 16)
  | 7 => some ⟨strip236Cell7, input7.certify checked7⟩
  | 8 => some ⟨strip236Cell8, input8.certify checked8⟩
  | 9 => some ⟨strip236Cell9, input9.certify checked9⟩
  | _ => none

theorem covers1 : strip236Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step16.Leaves.Strip236
