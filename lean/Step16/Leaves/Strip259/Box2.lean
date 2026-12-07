module

public import Step16.CountPlacement.Strip259

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip259

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input8 : CountLeafInput :=
  ⟨(53/64),
   [],
   [⟨5, (37/120), (13/42), 0, (240944691/10000000000), (924594659/500000000), (2000000000000000000000/77665951356019416487839), 2⟩],
   [⟨5, (37/120), (13/42), (1/4), (27834391/100000000), (924594659/500000000), (12500000000000000000000/77665951356019416487839), 2⟩],
   (4548030000000/7091016287857)⟩

theorem checked8 : input8.check 16 strip259Cell8 strip259Box2.domain := by decide +kernel

def input9 : CountLeafInput :=
  ⟨(53/64),
   [0],
   [⟨5, (37/120), (13/42), (1/4), (27834391/100000000), (924594659/500000000), (12500000000000000000000/77665951356019416487839), 2⟩],
   [⟨5, (37/120), (13/42), (1/2), (2635645713/5000000000), (924594659/500000000), (23000000000000000000000/77665951356019416487839), 3⟩],
   (8138580000000/7091016287857)⟩

theorem checked9 : input9.check 16 strip259Cell9 strip259Box2.domain := by decide +kernel

def input10 : CountLeafInput :=
  ⟨(41/64),
   [1],
   [⟨6, (37/120), (13/42), (-1/2), (-354805951/1000000000), (924594659/500000000), (23000000000000000000000/77665951356019416487839), 3⟩],
   [⟨6, (37/120), (13/42), 0, (425076179/2000000000), (924594659/500000000), (44000000000000000000000/77665951356019416487839), 4⟩],
   (44442328558702830993/35455081439285000000)⟩

theorem checked10 : input10.check 16 strip259Cell10 strip259Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip259Box2.domain 16)
  | 8 => some ⟨strip259Cell8, input8.certify checked8⟩
  | 9 => some ⟨strip259Cell9, input9.certify checked9⟩
  | 10 => some ⟨strip259Cell10, input10.certify checked10⟩
  | _ => none

theorem covers2 : strip259Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Step16.Leaves.Strip259
