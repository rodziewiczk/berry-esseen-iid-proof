module

public import Seventeen.CountPlacement.Strip280

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip280

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input7 : CountLeafInput :=
  ⟨(51/64),
   [1],
   [⟨6, (1/3), (281/840), (-3/4), (-1858967737/2500000000), (4863447669/2500000000), (-573437500000000000000/2553310025721505627731), 2⟩],
   [⟨6, (1/3), (281/840), (-1/2), (-4858815107/10000000000), (4863447669/2500000000), (-245312500000000000000/2553310025721505627731), 2⟩],
   (-7838138276844579763076464072814891871/26891550166134638896000000000000000000)⟩

theorem checked7 : input7.check 17 strip280Cell7 strip280Box1.domain := by decide +kernel

def input8 : CountLeafInput :=
  ⟨(51/64),
   [],
   [⟨6, (1/3), (281/840), (-1/2), (-4858815107/10000000000), (4863447669/2500000000), (-245312500000000000000/2553310025721505627731), 2⟩],
   [⟨6, (1/3), (281/840), 0, (86949933/2500000000), (4863447669/2500000000), (32875000000000000000000/204264802101062600778909), 2⟩],
   (1557757140265274157/4714045207000000000)⟩

theorem checked8 : input8.check 17 strip280Cell8 strip280Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip280Box1.domain 17)
  | 7 => some ⟨strip280Cell7, input7.certify checked7⟩
  | 8 => some ⟨strip280Cell8, input8.certify checked8⟩
  | _ => none

theorem covers1 : strip280Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip280
