module

public import Seventeen.CountPlacement.Strip297

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip297

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(71/64),
   [0],
   [⟨5, (99/280), (149/420), (1/4), (1404504249/5000000000), (30822863/15625000), (-164000000000000000000000/414259278668577583984743), 3⟩],
   [⟨5, (99/280), (149/420), (1/2), (1358829633/2500000000), (30822863/15625000), (-111500000000000000000000/414259278668577583984743), 2⟩],
   (-492279885934520168231984531552222979/600540080931702636500000000000000000)⟩

theorem checked0 : input0.check 17 strip297Cell0 strip297Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨6, (99/280), (149/420), (-1/2), (-1006379149/2000000000), (30822863/15625000), (-111500000000000000000000/414259278668577583984743), 2⟩],
   [⟨6, (99/280), (17/48), 0, 0, (4929791363/2500000000), (-312500000000000000000/29578748177403492034209), 2⟩, ⟨6, (17/48), (149/420), 0, 0, (30822863/15625000), (-500000000000000000000/31866098359121352614211), 2⟩],
   (-3074338522675000000/171754463146466954039)⟩

theorem checked1 : input1.check 17 strip297Cell1 strip297Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨6, (99/280), (17/48), 0, 0, (4929791363/2500000000), (-312500000000000000000/29578748177403492034209), 2⟩, ⟨6, (17/48), (149/420), 0, 0, (30822863/15625000), (-500000000000000000000/31866098359121352614211), 2⟩],
   [⟨6, (99/280), (149/420), (1/4), (1258037413/5000000000), (30822863/15625000), (230000000000000000000/2071296393776316373779), 2⟩],
   (37421510000000/85666815437841)⟩

theorem checked2 : input2.check 17 strip297Cell2 strip297Box0.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(7/8),
   [0],
   [⟨6, (99/280), (149/420), (1/4), (1258037413/5000000000), (30822863/15625000), (230000000000000000000/2071296393776316373779), 2⟩],
   [⟨6, (99/280), (149/420), (1/2), (250746461/500000000), (30822863/15625000), (492500000000000000000/2071296393776316373779), 3⟩],
   (76518610000000/85666815437841)⟩

theorem checked3 : input3.check 17 strip297Cell3 strip297Box0.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(11/16),
   [(3/2)],
   [⟨7, (99/280), (149/420), (-1/2), (-4165367013/10000000000), (30822863/15625000), (492500000000000000000/2071296393776316373779), 3⟩],
   [⟨7, (99/280), (149/420), 0, (1342806717/10000000000), (30822863/15625000), (1017500000000000000000/2071296393776316373779), 3⟩],
   (13907622618546099989/13385439912162656250)⟩

theorem checked4 : input4.check 17 strip297Cell4 strip297Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip297Box0.domain 17)
  | 0 => some ⟨strip297Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip297Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip297Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip297Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip297Cell4, input4.certify checked4⟩
  | _ => none

theorem covers0 : strip297Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip297
