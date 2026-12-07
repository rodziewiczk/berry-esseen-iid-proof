module

public import Seventeen.CountPlacement.Strip224

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip224

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input9 : CountLeafInput :=
  ⟨(61/64),
   [],
   [⟨4, (4/15), (567931494289373/2125000000000000), (1/8), (416657621/2500000000), (18245987079/10000000000), (-104612988578746000000/456149676912037156499), 2⟩],
   [⟨4, (4/15), (567931494289373/2125000000000000), (3/16), (2292455637/10000000000), (18245987079/10000000000), (-88987988578746000000/456149676912037156499), 2⟩],
   (-134449490556460576385458827242431531578125/186589201437610846504226416208168971044788)⟩

theorem checked9 : input9.check 17 strip224Cell9 strip224Box2.domain := by decide +kernel

def input10 : CountLeafInput :=
  ⟨(47/64),
   [(5/4)],
   [⟨5, (4/15), (15/56), (-13/16), (-1538193767/2000000000), (4564718499/2500000000), (-25625000000000000000000/127812117969684822389023), 2⟩],
   [⟨5, (4/15), (15/56), (-3/4), (-3512861109/5000000000), (4564718499/2500000000), (-21250000000000000000000/127812117969684822389023), 2⟩],
   (-5079922920301932139093962436533316663/8622349003161864300000000000000000000)⟩

theorem checked10 : input10.check 17 strip224Cell10 strip224Box2.domain := by decide +kernel

def input11 : CountLeafInput :=
  ⟨(47/64),
   [1],
   [⟨5, (4/15), (15/56), (-3/4), (-3512861109/5000000000), (4564718499/2500000000), (-21250000000000000000000/127812117969684822389023), 2⟩],
   [⟨5, (4/15), (15/56), (-1/2), (-1083620997/2500000000), (4564718499/2500000000), (-3750000000000000000000/127812117969684822389023), 2⟩],
   (-12016070202734375/172446980063237286)⟩

theorem checked11 : input11.check 17 strip224Cell11 strip224Box2.domain := by decide +kernel

def input12 : CountLeafInput :=
  ⟨(47/64),
   [(7/4)],
   [⟨5, (4/15), (15/56), (-1/2), (-1083620997/2500000000), (4564718499/2500000000), (-3750000000000000000000/127812117969684822389023), 2⟩],
   [⟨5, (4/15), (15/56), 0, (1027321669/10000000000), (4564718499/2500000000), (7812500000000000000000/31953029499644390190067), 3⟩],
   (2753230336469469819/7783012841120000000)⟩

theorem checked12 : input12.check 17 strip224Cell12 strip224Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip224Box2.domain 17)
  | 9 => some ⟨strip224Cell9, input9.certify checked9⟩
  | 10 => some ⟨strip224Cell10, input10.certify checked10⟩
  | 11 => some ⟨strip224Cell11, input11.certify checked11⟩
  | 12 => some ⟨strip224Cell12, input12.certify checked12⟩
  | _ => none

theorem covers2 : strip224Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip224
