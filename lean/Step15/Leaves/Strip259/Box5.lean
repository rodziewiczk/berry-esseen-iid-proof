module

public import Step15.CountPlacement.Strip259

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip259

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input30 : CountLeafInput :=
  ⟨(3/4),
   [1],
   [⟨5, (37/120), (13/42), (-3/4), (-113640949/156250000), (8952349291/5000000000), (-13750000000000000000000/62666445021676010185503), 2⟩],
   [⟨5, (37/120), (13/42), (-1/2), (-1162121697/2500000000), (8952349291/5000000000), (-5000000000000000000000/62666445021676010185503), 2⟩],
   (-6452668125529800978491873086566231/28943010057123168037109375000000000)⟩

theorem checked30 : input30.check 15 strip259Cell30 strip259Box5.domain := by decide +kernel

def input31 : CountLeafInput :=
  ⟨(3/4),
   [(7/4)],
   [⟨5, (37/120), (13/42), (-1/2), (-1162121697/2500000000), (8952349291/5000000000), (-5000000000000000000000/62666445021676010185503), 2⟩],
   [⟨5, (37/120), (13/42), 0, (635943923/10000000000), (8952349291/5000000000), (156250000000000000000/783330562940595403797), 3⟩],
   (3067692903795987/7967434031300000)⟩

theorem checked31 : input31.check 15 strip259Cell31 strip259Box5.domain := by decide +kernel

def lookup5 : ℕ → Option (CertifiedRectangle strip259Box5.domain 15)
  | 30 => some ⟨strip259Cell30, input30.certify checked30⟩
  | 31 => some ⟨strip259Cell31, input31.certify checked31⟩
  | _ => none

theorem covers5 : strip259Box5.checkLeaves lookup5 := by decide +kernel

end Sharp.Step15.Leaves.Strip259
