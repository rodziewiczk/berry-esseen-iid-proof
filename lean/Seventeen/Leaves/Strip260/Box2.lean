module

public import Seventeen.CountPlacement.Strip260

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip260

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input9 : CountLeafInput :=
  ⟨(29/32),
   [],
   [⟨5, (13/42), (87/280), 0, (30276907/5000000000), (1908115723/1000000000), (-3950000000000000000000/26713620120872456434201), 2⟩],
   [⟨5, (13/42), (87/280), (1/2), (2554559039/5000000000), (1908115723/1000000000), (1906250000000000000000/16696012579157052071637), 2⟩],
   (139632500000/290476821973)⟩

theorem checked9 : input9.check 17 strip260Cell9 strip260Box2.domain := by decide +kernel

def input10 : CountLeafInput :=
  ⟨(23/32),
   [(3/2)],
   [⟨6, (13/42), (87/280), (-1/2), (-4301368297/10000000000), (1908115723/1000000000), (1906250000000000000000/16696012579157052071637), 2⟩],
   [⟨6, (13/42), (87/280), 0, (289993021/2500000000), (1908115723/1000000000), (2093750000000000000000/5565337526385684023879), 3⟩],
   (636071677244492643/558609273025000000)⟩

theorem checked10 : input10.check 17 strip260Cell10 strip260Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip260Box2.domain 17)
  | 9 => some ⟨strip260Cell9, input9.certify checked9⟩
  | 10 => some ⟨strip260Cell10, input10.certify checked10⟩
  | _ => none

theorem covers2 : strip260Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip260
