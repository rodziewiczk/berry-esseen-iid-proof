module

public import Seventeen.CountPlacement.Strip225

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip225

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input8 : CountLeafInput :=
  ⟨(3/4),
   [(5/4)],
   [⟨5, (15/56), (113/420), (-13/16), (-963096929/1250000000), (18284520671/10000000000), (-7375000000000000000000/34906812186694833428463), 2⟩],
   [⟨5, (15/56), (113/420), (-3/4), (-704365357/1000000000), (18284520671/10000000000), (-68000000000000000000000/383974934053643167713093), 2⟩],
   (-570561175210804712801602529338710247761/908017349943276290093750000000000000000)⟩

theorem checked8 : input8.check 17 strip225Cell8 strip225Box2.domain := by decide +kernel

def input9 : CountLeafInput :=
  ⟨(3/4),
   [1],
   [⟨5, (15/56), (113/420), (-3/4), (-704365357/1000000000), (18284520671/10000000000), (-68000000000000000000000/383974934053643167713093), 2⟩],
   [⟨5, (15/56), (113/420), (-1/2), (-4366651687/10000000000), (18284520671/10000000000), (-15500000000000000000000/383974934053643167713093), 2⟩],
   (-3232946129070000000/29056555198184841283)⟩

theorem checked9 : input9.check 17 strip225Cell9 strip225Box2.domain := by decide +kernel

def input10 : CountLeafInput :=
  ⟨(3/4),
   [(7/4)],
   [⟨5, (15/56), (113/420), (-1/2), (-4366651687/10000000000), (18284520671/10000000000), (-15500000000000000000000/383974934053643167713093), 2⟩],
   [⟨5, (15/56), (113/420), 0, (979167041/10000000000), (18284520671/10000000000), (895000000000000000000/3839749341403215134517), 3⟩],
   (20016883837340849767/56739226280312500000)⟩

theorem checked10 : input10.check 17 strip225Cell10 strip225Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip225Box2.domain 17)
  | 8 => some ⟨strip225Cell8, input8.certify checked8⟩
  | 9 => some ⟨strip225Cell9, input9.certify checked9⟩
  | 10 => some ⟨strip225Cell10, input10.certify checked10⟩
  | _ => none

theorem covers2 : strip225Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip225
