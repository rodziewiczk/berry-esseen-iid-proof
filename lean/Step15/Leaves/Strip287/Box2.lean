module

public import Step15.CountPlacement.Strip287

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip287

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input64 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨5, (41/120), (12/35), 0, (348761/2000000000), (919183311/500000000), (-10000000000000000000000/128685663526799676911943), 2⟩],
   [⟨5, (41/120), (12/35), (1/2), (1263109589/2500000000), (919183311/500000000), (24414062500000000000/125669593314398229327), 2⟩],
   (5454000000/7778002457)⟩

theorem checked64 : input64.check 15 strip287Cell64 strip287Box2.domain := by decide +kernel

def input65 : CountLeafInput :=
  ⟨(43/64),
   [1],
   [⟨6, (41/120), (12/35), (-1/2), (-4158888339/10000000000), (919183311/500000000), (24414062500000000000/125669593314398229327), 2⟩],
   [⟨6, (41/120), (12/35), 0, (275035307/2000000000), (919183311/500000000), (19531250000000000000/41889864438132743109), 3⟩],
   (83683299444957/79692648125000)⟩

theorem checked65 : input65.check 15 strip287Cell65 strip287Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip287Box2.domain 15)
  | 64 => some ⟨strip287Cell64, input64.certify checked64⟩
  | 65 => some ⟨strip287Cell65, input65.certify checked65⟩
  | _ => none

theorem covers2 : strip287Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Step15.Leaves.Strip287
