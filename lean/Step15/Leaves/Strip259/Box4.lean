module

public import Step15.CountPlacement.Strip259

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip259

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input27 : CountLeafInput :=
  ⟨(3/4),
   [(5/4)],
   [⟨5, (37/120), (13/42), (-3/4), (-113640949/156250000), (8952349291/5000000000), (-13750000000000000000000/62666445021676010185503), 2⟩],
   [⟨5, (37/120), (13/42), (-1/2), (-1162121697/2500000000), (8952349291/5000000000), (-5000000000000000000000/62666445021676010185503), 2⟩],
   (-23468005807606783125313332341949/104105674883653074453125000000000)⟩

theorem checked27 : input27.check 15 strip259Cell27 strip259Box4.domain := by decide +kernel

def input28 : CountLeafInput :=
  ⟨(3/4),
   [1],
   [⟨5, (37/120), (13/42), (-1/2), (-1162121697/2500000000), (8952349291/5000000000), (-5000000000000000000000/62666445021676010185503), 2⟩],
   [⟨5, (37/120), (13/42), (-1/4), (-1994598531/10000000000), (8952349291/5000000000), (15625000000000000000/261110187646865134599), 2⟩],
   (1795275000000/7091016287857)⟩

theorem checked28 : input28.check 15 strip259Cell28 strip259Box4.domain := by decide +kernel

def input29 : CountLeafInput :=
  ⟨(3/4),
   [],
   [⟨5, (37/120), (13/42), (-1/4), (-1994598531/10000000000), (8952349291/5000000000), (15625000000000000000/261110187646865134599), 2⟩],
   [⟨5, (37/120), (13/42), 0, (635943923/10000000000), (8952349291/5000000000), (156250000000000000000/783330562940595403797), 3⟩],
   (54406779330218409/141820325757140000)⟩

theorem checked29 : input29.check 15 strip259Cell29 strip259Box4.domain := by decide +kernel

def lookup4 : ℕ → Option (CertifiedRectangle strip259Box4.domain 15)
  | 27 => some ⟨strip259Cell27, input27.certify checked27⟩
  | 28 => some ⟨strip259Cell28, input28.certify checked28⟩
  | 29 => some ⟨strip259Cell29, input29.certify checked29⟩
  | _ => none

theorem covers4 : strip259Box4.checkLeaves lookup4 := by decide +kernel

end Sharp.Step15.Leaves.Strip259
