module

public import Step15.CountPlacement.Strip225

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip225

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input7 : CountLeafInput :=
  ⟨(13/16),
   [(5/4)],
   [⟨4, (15/56), (113/420), (-13/16), (-7508191517/10000000000), (4293829123/2500000000), (-59375000000000000000000/120227215436111179321401), 3⟩],
   [⟨4, (15/56), (113/420), (-3/4), (-6938673957/10000000000), (4293829123/2500000000), (-55000000000000000000000/120227215436111179321401), 3⟩],
   (-241546186442431762693478133521724513/171531005616916705468750000000000000)⟩

theorem checked7 : input7.check 15 strip225Cell7 strip225Box1.domain := by decide +kernel

def input8 : CountLeafInput :=
  ⟨(13/16),
   [(5/4)],
   [⟨4, (15/56), (113/420), (-3/4), (-6938673957/10000000000), (4293829123/2500000000), (-55000000000000000000000/120227215436111179321401), 3⟩],
   [⟨4, (15/56), (113/420), (-1/2), (-1142841149/2500000000), (4293829123/2500000000), (-12500000000000000000000/40075738478703726440467), 3⟩],
   (-208966143356250000/219559687189653383)⟩

theorem checked8 : input8.check 15 strip225Cell8 strip225Box1.domain := by decide +kernel

def input9 : CountLeafInput :=
  ⟨(13/16),
   [(5/4)],
   [⟨4, (15/56), (113/420), (-1/2), (-1142841149/2500000000), (4293829123/2500000000), (-12500000000000000000000/40075738478703726440467), 3⟩],
   [⟨4, (15/56), (113/420), (-1/4), (-2094298727/10000000000), (4293829123/2500000000), (-20000000000000000000000/120227215436111179321401), 2⟩],
   (-122696451552392706740661/175647749751722706400000)⟩

theorem checked9 : input9.check 15 strip225Cell9 strip225Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip225Box1.domain 15)
  | 7 => some ⟨strip225Cell7, input7.certify checked7⟩
  | 8 => some ⟨strip225Cell8, input8.certify checked8⟩
  | 9 => some ⟨strip225Cell9, input9.certify checked9⟩
  | _ => none

theorem covers1 : strip225Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step15.Leaves.Strip225
