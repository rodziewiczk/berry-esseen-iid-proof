module

public import Step15.CountPlacement.Strip244

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip244

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(29/32),
   [],
   [⟨4, (61/210), (7/24), (-1/2), (-2296230703/5000000000), (17603858479/10000000000), (-625000000000000000000/1257418462635100104557), 3⟩],
   [⟨4, (61/210), (7/24), 0, (175122041/10000000000), (17603858479/10000000000), (-1875000000000000000000/8801929238445700731899), 2⟩],
   (-39962625198860610309333557319851366536519475271/63437000754028618750000000000000000000000000000)⟩

theorem checked0 : input0.check 15 strip244Cell0 strip244Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(29/32),
   [],
   [⟨4, (290774630974399/1000000000000000), (7/24), 0, (110751629/5000000000), (17603858479/10000000000), (-1875000000000000000000/8801929238445700731899), 2⟩],
   [⟨4, (290774630974399/1000000000000000), (7/24), (1/8), (368153241/2500000000), (17603858479/10000000000), (-1250000000000000000000/8801929238445700731899), 2⟩],
   (-51308230006630377096507439081938057249323316819/74923120830594255940262832737079369703139888000)⟩

theorem checked1 : input1.check 15 strip244Cell1 strip244Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip244Box0.domain 15)
  | 0 => some ⟨strip244Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip244Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip244Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step15.Leaves.Strip244
