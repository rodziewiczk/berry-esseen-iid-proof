module

public import Step15.CountPlacement.Strip278

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip278

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input3 : CountLeafInput :=
  ⟨(27/32),
   [(5/4)],
   [⟨5, (139/420), (93/280), (-1/2), (-4913486823/10000000000), (18241051763/10000000000), (-2109375000000000000000/7980460144571298365443), 2⟩],
   [⟨5, (139/420), (93/280), (-1/4), (-482402413/2000000000), (18241051763/10000000000), (-1015625000000000000000/7980460144571298365443), 2⟩],
   (-6863756454416124281531692347090360831/18710672591124347857300000000000000000)⟩

theorem checked3 : input3.check 15 strip278Cell3 strip278Box1.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(27/32),
   [],
   [⟨5, (139/420), (93/280), (-1/4), (-482402413/2000000000), (18241051763/10000000000), (-1015625000000000000000/7980460144571298365443), 2⟩],
   [⟨5, (139/420), (93/280), 0, (133387427/10000000000), (18241051763/10000000000), (39062500000000000000/3990230073133894562679), 2⟩],
   (785432812500/11487153041671)⟩

theorem checked4 : input4.check 15 strip278Cell4 strip278Box1.domain := by decide +kernel

def input5 : CountLeafInput :=
  ⟨(27/32),
   [],
   [⟨5, (139/420), (93/280), 0, (133387427/10000000000), (18241051763/10000000000), (39062500000000000000/3990230073133894562679), 2⟩],
   [⟨5, (139/420), (93/280), (1/16), (385491969/5000000000), (18241051763/10000000000), (19531250000000000000/443358897014877173631), 2⟩],
   (2159940234375/11487153041671)⟩

theorem checked5 : input5.check 15 strip278Cell5 strip278Box1.domain := by decide +kernel

def input6 : CountLeafInput :=
  ⟨(53/64),
   [],
   [⟨5, (139/420), (557/1680), (1/16), (217325621/2500000000), (227910239/125000000), (97656250000000000000/1994214591358400092941), 2⟩],
   [⟨5, (139/420), (557/1680), (1/8), (1506063429/10000000000), (227910239/125000000), (166015625000000000000/1994214591358400092941), 2⟩],
   (3534447656250/11487153041671)⟩

theorem checked6 : input6.check 15 strip278Cell6 strip278Box1.domain := by decide +kernel

def input7 : CountLeafInput :=
  ⟨(27/32),
   [],
   [⟨5, (557/1680), (93/280), (1/16), (429991309/5000000000), (18241051763/10000000000), (19531250000000000000/443358897014877173631), 2⟩],
   [⟨5, (557/1680), (93/280), (1/8), (374154389/2500000000), (18241051763/10000000000), (312500000000000000000/3990230073133894562679), 2⟩],
   (854550900000000/2944714164581683)⟩

theorem checked7 : input7.check 15 strip278Cell7 strip278Box1.domain := by decide +kernel

def input8 : CountLeafInput :=
  ⟨(53/64),
   [],
   [⟨5, (139/420), (557/1680), (1/8), (1506063429/10000000000), (227910239/125000000), (166015625000000000000/1994214591358400092941), 2⟩],
   [⟨5, (139/420), (557/1680), (3/16), (1070505019/5000000000), (227910239/125000000), (78125000000000000000/664738197119466697647), 2⟩],
   (68397899992133370183/183794448666736000000)⟩

theorem checked8 : input8.check 15 strip278Cell8 strip278Box1.domain := by decide +kernel

def input9 : CountLeafInput :=
  ⟨(27/32),
   [],
   [⟨5, (557/1680), (93/280), (1/8), (374154389/2500000000), (18241051763/10000000000), (312500000000000000000/3990230073133894562679), 2⟩],
   [⟨5, (557/1680), (93/280), (3/16), (2131546621/10000000000), (18241051763/10000000000), (449218750000000000000/3990230073133894562679), 2⟩],
   (68397899992133370183/184044635286355187500)⟩

theorem checked9 : input9.check 15 strip278Cell9 strip278Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip278Box1.domain 15)
  | 3 => some ⟨strip278Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip278Cell4, input4.certify checked4⟩
  | 5 => some ⟨strip278Cell5, input5.certify checked5⟩
  | 6 => some ⟨strip278Cell6, input6.certify checked6⟩
  | 7 => some ⟨strip278Cell7, input7.certify checked7⟩
  | 8 => some ⟨strip278Cell8, input8.certify checked8⟩
  | 9 => some ⟨strip278Cell9, input9.certify checked9⟩
  | _ => none

theorem covers1 : strip278Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step15.Leaves.Strip278
