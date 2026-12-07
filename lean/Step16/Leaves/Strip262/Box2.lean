module

public import Step16.CountPlacement.Strip262

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip262

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input7 : CountLeafInput :=
  ⟨(27/32),
   [],
   [⟨5, (131/420), (263/840), 0, (17955393/1000000000), (2318763733/1250000000), (-100000000/19477615353), 2⟩],
   [⟨5, (131/420), (263/840), (1/4), (42490163/156250000), (2318763733/1250000000), (25250000000000000000000/194776153572048694038393), 2⟩],
   (3261416250000/6263922645269)⟩

theorem checked7 : input7.check 16 strip262Cell7 strip262Box2.domain := by decide +kernel

def input8 : CountLeafInput :=
  ⟨(27/32),
   [0],
   [⟨5, (131/420), (263/840), (1/4), (42490163/156250000), (2318763733/1250000000), (25250000000000000000000/194776153572048694038393), 2⟩],
   [⟨5, (131/420), (263/840), (1/2), (5215264993/10000000000), (2318763733/1250000000), (51500000000000000000000/194776153572048694038393), 3⟩],
   (6403147500000/6263922645269)⟩

theorem checked8 : input8.check 16 strip262Cell8 strip262Box2.domain := by decide +kernel

def input9 : CountLeafInput :=
  ⟨(21/32),
   [1],
   [⟨6, (131/420), (263/840), (-1/2), (-3724227001/10000000000), (2318763733/1250000000), (51500000000000000000000/194776153572048694038393), 3⟩],
   [⟨6, (131/420), (263/840), 0, (1910460239/10000000000), (2318763733/1250000000), (8000000000000000000000/14982781044003745695261), 4⟩],
   (304533581460685004673/250556905810760000000)⟩

theorem checked9 : input9.check 16 strip262Cell9 strip262Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip262Box2.domain 16)
  | 7 => some ⟨strip262Cell7, input7.certify checked7⟩
  | 8 => some ⟨strip262Cell8, input8.certify checked8⟩
  | 9 => some ⟨strip262Cell9, input9.certify checked9⟩
  | _ => none

theorem covers2 : strip262Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Step16.Leaves.Strip262
