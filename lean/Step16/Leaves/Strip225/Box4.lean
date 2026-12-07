module

public import Step16.CountPlacement.Strip225

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip225

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input48 : CountLeafInput :=
  ⟨(57/64),
   [],
   [⟨4, (15/56), (113/420), (-1/4), (-2163095817/10000000000), (8869295299/5000000000), (-29125000000/93127600629), 2⟩],
   [⟨4, (15/56), (113/420), 0, (11822067/400000000), (8869295299/5000000000), (-16000000000/93127600629), 2⟩],
   (-5039410805089037563939778827959758433/8731622763279112726562500000000000000)⟩

theorem checked48 : input48.check 16 strip225Cell48 strip225Box4.domain := by decide +kernel

def input49 : CountLeafInput :=
  ⟨(57/64),
   [],
   [⟨4, (15/56), (113/420), 0, (11822067/400000000), (8869295299/5000000000), (-16000000000/93127600629), 2⟩],
   [⟨4, (15/56), (113/420), (1/8), (96780361/625000000), (8869295299/5000000000), (-9437500000/93127600629), 2⟩],
   (-5131857002795103300133869/10914528454098890908203125)⟩

theorem checked49 : input49.check 16 strip225Cell49 strip225Box4.domain := by decide +kernel

def lookup4 : ℕ → Option (CertifiedRectangle strip225Box4.domain 16)
  | 48 => some ⟨strip225Cell48, input48.certify checked48⟩
  | 49 => some ⟨strip225Cell49, input49.certify checked49⟩
  | _ => none

theorem covers4 : strip225Box4.checkLeaves lookup4 := by decide +kernel

end Sharp.Step16.Leaves.Strip225
