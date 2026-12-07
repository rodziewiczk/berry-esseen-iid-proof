module

public import Eighteen.CountPlacement.Strip240

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Eighteen.Leaves.Strip240

open Sharp.Eighteen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input9 : CountLeafInput :=
  ⟨(45/64),
   [1],
   [⟨6, (2/7), (241/840), (-3/4), (-6854882321/10000000000), (95950867/50000000), (1562500000000000000/34982086928930676073), 2⟩],
   [⟨6, (2/7), (241/840), (-1/2), (-989179681/2500000000), (95950867/50000000), (18359375000000000000/104946260786792028219), 2⟩],
   (17281250/22364057)⟩

theorem checked9 : input9.check 18 strip240Cell9 strip240Box2.domain := by decide +kernel

def input10 : CountLeafInput :=
  ⟨(45/64),
   [(3/2)],
   [⟨6, (2/7), (241/840), (-1/2), (-989179681/2500000000), (95950867/50000000), (18359375000000000000/104946260786792028219), 2⟩],
   [⟨6, (2/7), (241/840), 0, (795519117/5000000000), (95950867/50000000), (15234375000000000000/34982086928930676073), 4⟩],
   (2993955453379881809/1789124560000000000)⟩

theorem checked10 : input10.check 18 strip240Cell10 strip240Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip240Box2.domain 18)
  | 9 => some ⟨strip240Cell9, input9.certify checked9⟩
  | 10 => some ⟨strip240Cell10, input10.certify checked10⟩
  | _ => none

theorem covers2 : strip240Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Eighteen.Leaves.Strip240
