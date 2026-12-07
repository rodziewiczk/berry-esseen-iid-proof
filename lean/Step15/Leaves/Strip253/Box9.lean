module

public import Step15.CountPlacement.Strip253

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip253

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input67 : CountLeafInput :=
  ⟨(47/64),
   [(3/2)],
   [⟨5, (253/840), (127/420), (-1/2), (-1124316343/2500000000), (17788200247/10000000000), (-1250000000000000000000/62258700859402182273873), 2⟩],
   [⟨5, (253/840), (127/420), (-1/4), (-895205443/5000000000), (17788200247/10000000000), (31250000000000000000/259411253637390412971), 2⟩],
   (326740050000000/681331781476181)⟩

theorem checked67 : input67.check 15 strip253Cell67 strip253Box9.domain := by decide +kernel

def input68 : CountLeafInput :=
  ⟨(47/64),
   [],
   [⟨5, (253/840), (127/420), (-1/4), (-895205443/5000000000), (17788200247/10000000000), (31250000000000000000/259411253637390412971), 2⟩],
   [⟨5, (253/840), (127/420), 0, (217187341/2500000000), (17788200247/10000000000), (203125000000000000000/778233760912171238913), 3⟩],
   (678613950000000/681331781476181)⟩

theorem checked68 : input68.check 15 strip253Cell68 strip253Box9.domain := by decide +kernel

def input69 : CountLeafInput :=
  ⟨(47/64),
   [],
   [⟨5, (253/840), (127/420), 0, (217187341/2500000000), (17788200247/10000000000), (203125000000000000000/778233760912171238913), 3⟩],
   [⟨5, (253/840), (127/420), (1/2), (365401101/625000000), (17788200247/10000000000), (46875000000000000000/86470417879130137657), 4⟩],
   (59697943748486510859/38712033038419375000)⟩

theorem checked69 : input69.check 15 strip253Cell69 strip253Box9.domain := by decide +kernel

def lookup9 : ℕ → Option (CertifiedRectangle strip253Box9.domain 15)
  | 67 => some ⟨strip253Cell67, input67.certify checked67⟩
  | 68 => some ⟨strip253Cell68, input68.certify checked68⟩
  | 69 => some ⟨strip253Cell69, input69.certify checked69⟩
  | _ => none

theorem covers9 : strip253Box9.checkLeaves lookup9 := by decide +kernel

end Sharp.Step15.Leaves.Strip253
