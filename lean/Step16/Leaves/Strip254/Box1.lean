module

public import Step16.CountPlacement.Strip254

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip254

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input7 : CountLeafInput :=
  ⟨(13/16),
   [1],
   [⟨5, (127/420), (17/56), (-5/8), (-3012913219/5000000000), (18391990271/10000000000), (-8437500000/32185982969), 2⟩],
   [⟨5, (127/420), (17/56), (-1/2), (-2384968983/5000000000), (18391990271/10000000000), (-6250000000/32185982969), 2⟩],
   (-1506436199632728700065000550780989887/2435849514605819592843750000000000000)⟩

theorem checked7 : input7.check 16 strip254Cell7 strip254Box1.domain := by decide +kernel

def input8 : CountLeafInput :=
  ⟨(13/16),
   [1],
   [⟨5, (127/420), (17/56), (-1/2), (-2384968983/5000000000), (18391990271/10000000000), (-6250000000/32185982969), 2⟩],
   [⟨5, (127/420), (17/56), (-3/8), (-3497371403/10000000000), (18391990271/10000000000), (-4062500000/32185982969), 2⟩],
   (-30415429867637500000/77947184467386226971)⟩

theorem checked8 : input8.check 16 strip254Cell8 strip254Box1.domain := by decide +kernel

def input9 : CountLeafInput :=
  ⟨(13/16),
   [],
   [⟨5, (127/420), (17/56), (-3/8), (-3497371403/10000000000), (18391990271/10000000000), (-4062500000/32185982969), 2⟩],
   [⟨5, (127/420), (17/56), (-1/4), (-276730687/1250000000), (18391990271/10000000000), (-1875000000/32185982969), 2⟩],
   (-12713829217895312500/77947184467386226971)⟩

theorem checked9 : input9.check 16 strip254Cell9 strip254Box1.domain := by decide +kernel

def input10 : CountLeafInput :=
  ⟨(13/16),
   [],
   [⟨5, (127/420), (17/56), (-1/4), (-276730687/1250000000), (18391990271/10000000000), (-1875000000/32185982969), 2⟩],
   [⟨5, (127/420), (17/56), 0, (90556297/2500000000), (18391990271/10000000000), (1220703125000000000/15715812000003928953), 2⟩],
   (9495010000000/28484360339649)⟩

theorem checked10 : input10.check 16 strip254Cell10 strip254Box1.domain := by decide +kernel

def input11 : CountLeafInput :=
  ⟨(13/16),
   [],
   [⟨5, (127/420), (17/56), 0, (90556297/2500000000), (18391990271/10000000000), (1220703125000000000/15715812000003928953), 2⟩],
   [⟨5, (127/420), (17/56), (1/8), (82105687/500000000), (18391990271/10000000000), (762939453125000000/5238604000001309651), 2⟩],
   (3348332186917647699/9494786779883000000)⟩

theorem checked11 : input11.check 16 strip254Cell11 strip254Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip254Box1.domain 16)
  | 7 => some ⟨strip254Cell7, input7.certify checked7⟩
  | 8 => some ⟨strip254Cell8, input8.certify checked8⟩
  | 9 => some ⟨strip254Cell9, input9.certify checked9⟩
  | 10 => some ⟨strip254Cell10, input10.certify checked10⟩
  | 11 => some ⟨strip254Cell11, input11.certify checked11⟩
  | _ => none

theorem covers1 : strip254Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step16.Leaves.Strip254
