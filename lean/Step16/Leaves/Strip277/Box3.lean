module

public import Step16.CountPlacement.Strip277

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip277

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input31 : CountLeafInput :=
  ⟨(59/64),
   [],
   [⟨5, (277/840), (37/112), 0, 0, (2351708427/1250000000), (-5000000000/32923917971), 2⟩, ⟨5, (37/112), (139/420), 0, 0, (9411119009/5000000000), (-968750000/6176046849), 2⟩],
   [⟨5, (277/840), (139/420), (1/2), (315482259/625000000), (9411119009/5000000000), (8600000000000000000000/79053399684019763349921), 2⟩],
   (31501092000000/73316708562119)⟩

theorem checked31 : input31.check 16 strip277Cell31 strip277Box3.domain := by decide +kernel

def input32 : CountLeafInput :=
  ⟨(23/32),
   [(3/2)],
   [⟨6, (277/840), (139/420), (-1/2), (-4403943179/10000000000), (9411119009/5000000000), (8600000000000000000000/79053399684019763349921), 2⟩],
   [⟨6, (277/840), (139/420), 0, (130126157/1250000000), (9411119009/5000000000), (29600000000000000000000/79053399684019763349921), 3⟩],
   (245322886485602566557/229114714256621875000)⟩

theorem checked32 : input32.check 16 strip277Cell32 strip277Box3.domain := by decide +kernel

def lookup3 : ℕ → Option (CertifiedRectangle strip277Box3.domain 16)
  | 31 => some ⟨strip277Cell31, input31.certify checked31⟩
  | 32 => some ⟨strip277Cell32, input32.certify checked32⟩
  | _ => none

theorem covers3 : strip277Box3.checkLeaves lookup3 := by decide +kernel

end Sharp.Step16.Leaves.Strip277
