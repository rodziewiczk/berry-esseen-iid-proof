module

public import Seventeen.CountPlacement.Strip280

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip280

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input9 : CountLeafInput :=
  ⟨(51/64),
   [],
   [⟨6, (1/3), (281/840), (-1/2), (-4858815107/10000000000), (4863447669/2500000000), (-245312500000000000000/2553310025721505627731), 2⟩],
   [⟨6, (1/3), (281/840), 0, (86949933/2500000000), (4863447669/2500000000), (32875000000000000000000/204264802101062600778909), 2⟩],
   (2992125000/4714045207)⟩

theorem checked9 : input9.check 17 strip280Cell9 strip280Box2.domain := by decide +kernel

def input10 : CountLeafInput :=
  ⟨(51/64),
   [],
   [⟨6, (1/3), (281/840), 0, (86949933/2500000000), (4863447669/2500000000), (32875000000000000000000/204264802101062600778909), 2⟩],
   [⟨6, (1/3), (281/840), (1/2), (2668254733/5000000000), (4863447669/2500000000), (85375000000000000000000/204264802101062600778909), 4⟩],
   (1938035690167461759/1885618082800000000)⟩

theorem checked10 : input10.check 17 strip280Cell10 strip280Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip280Box2.domain 17)
  | 9 => some ⟨strip280Cell9, input9.certify checked9⟩
  | 10 => some ⟨strip280Cell10, input10.certify checked10⟩
  | _ => none

theorem covers2 : strip280Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip280
