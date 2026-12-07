module

public import Eighteen.CountPlacement.Strip244

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Eighteen.Leaves.Strip244

open Sharp.Eighteen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(29/32),
   [(5/4)],
   [⟨5, (61/210), (7/24), (-3/4), (-3508160509/5000000000), (2410507597/1250000000), (-5000000000000000000000/9642030386922346413483), 3⟩],
   [⟨5, (61/210), (7/24), (-1/2), (-4734402943/10000000000), (2410507597/1250000000), (-1250000000000000000000/3214010128974115471161), 3⟩],
   (-9626032616597701614694204539004953/7560947647406157200000000000000000)⟩

theorem checked0 : input0.check 18 strip244Cell0 strip244Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(29/32),
   [1],
   [⟨5, (61/210), (7/24), (-1/2), (-4734402943/10000000000), (2410507597/1250000000), (-1250000000000000000000/3214010128974115471161), 3⟩],
   [⟨5, (61/210), (7/24), (-3/8), (-88678129/250000000), (2410507597/1250000000), (-3125000000000000000000/9642030386922346413483), 3⟩],
   (-348154309546875000/321340275014761681)⟩

theorem checked1 : input1.check 18 strip244Cell1 strip244Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(29/32),
   [],
   [⟨5, (61/210), (7/24), (-3/8), (-88678129/250000000), (2410507597/1250000000), (-3125000000000000000000/9642030386922346413483), 3⟩],
   [⟨5, (61/210), (7/24), (-1/4), (-583662409/2500000000), (2410507597/1250000000), (-2500000000000000000000/9642030386922346413483), 2⟩],
   (-282970653257812500/321340275014761681)⟩

theorem checked2 : input2.check 18 strip244Cell2 strip244Box0.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(29/32),
   [],
   [⟨5, (61/210), (7/24), (-1/4), (-583662409/2500000000), (2410507597/1250000000), (-2500000000000000000000/9642030386922346413483), 2⟩],
   [⟨5, (61/210), (7/24), 0, (3670477/250000000), (2410507597/1250000000), (-1250000000000000000000/9642030386922346413483), 2⟩],
   (-699064355516315759397/1080135378200879600000)⟩

theorem checked3 : input3.check 18 strip244Cell3 strip244Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip244Box0.domain 18)
  | 0 => some ⟨strip244Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip244Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip244Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip244Cell3, input3.certify checked3⟩
  | _ => none

theorem covers0 : strip244Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Eighteen.Leaves.Strip244
