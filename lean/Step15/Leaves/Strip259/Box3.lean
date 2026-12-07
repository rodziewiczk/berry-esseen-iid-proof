module

public import Step15.CountPlacement.Strip259

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip259

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input23 : CountLeafInput :=
  ⟨(3/4),
   [(5/4)],
   [⟨5, (37/120), (13/42), (-3/4), (-113640949/156250000), (8952349291/5000000000), (-13750000000000000000000/62666445021676010185503), 2⟩],
   [⟨5, (37/120), (13/42), (-5/8), (-596760377/1000000000), (8952349291/5000000000), (-3125000000000000000000/20888815007225336728501), 2⟩],
   (-645331331775941310999290150708646759/1437343938555057644392578125000000000)⟩

theorem checked23 : input23.check 15 strip259Cell23 strip259Box3.domain := by decide +kernel

def input24 : CountLeafInput :=
  ⟨(3/4),
   [1],
   [⟨5, (37/120), (13/42), (-5/8), (-596760377/1000000000), (8952349291/5000000000), (-3125000000000000000000/20888815007225336728501), 2⟩],
   [⟨5, (37/120), (13/42), (-1/2), (-1162121697/2500000000), (8952349291/5000000000), (-5000000000000000000000/62666445021676010185503), 2⟩],
   (-166946852840625000000/735920096540189513929)⟩

theorem checked24 : input24.check 15 strip259Cell24 strip259Box3.domain := by decide +kernel

def input25 : CountLeafInput :=
  ⟨(3/4),
   [1],
   [⟨5, (37/120), (13/42), (-1/2), (-1162121697/2500000000), (8952349291/5000000000), (-5000000000000000000000/62666445021676010185503), 2⟩],
   [⟨5, (37/120), (13/42), (-1/4), (-1994598531/10000000000), (8952349291/5000000000), (15625000000000000000/261110187646865134599), 2⟩],
   (1795275000000/7091016287857)⟩

theorem checked25 : input25.check 15 strip259Cell25 strip259Box3.domain := by decide +kernel

def input26 : CountLeafInput :=
  ⟨(3/4),
   [],
   [⟨5, (37/120), (13/42), (-1/4), (-1994598531/10000000000), (8952349291/5000000000), (15625000000000000000/261110187646865134599), 2⟩],
   [⟨5, (37/120), (13/42), 0, (635943923/10000000000), (8952349291/5000000000), (156250000000000000000/783330562940595403797), 3⟩],
   (2724065561166511581/7091016287857000000)⟩

theorem checked26 : input26.check 15 strip259Cell26 strip259Box3.domain := by decide +kernel

def lookup3 : ℕ → Option (CertifiedRectangle strip259Box3.domain 15)
  | 23 => some ⟨strip259Cell23, input23.certify checked23⟩
  | 24 => some ⟨strip259Cell24, input24.certify checked24⟩
  | 25 => some ⟨strip259Cell25, input25.certify checked25⟩
  | 26 => some ⟨strip259Cell26, input26.certify checked26⟩
  | _ => none

theorem covers3 : strip259Box3.checkLeaves lookup3 := by decide +kernel

end Sharp.Step15.Leaves.Strip259
