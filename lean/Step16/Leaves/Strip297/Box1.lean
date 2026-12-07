module

public import Step16.CountPlacement.Strip297

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip297

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input8 : CountLeafInput :=
  ⟨(51/64),
   [1],
   [⟨6, (99/280), (149/420), (-3/4), (-1497260563/2000000000), (19137644399/10000000000), (-22375000000/100472633079), 2⟩],
   [⟨6, (99/280), (149/420), (-1/2), (-153308993/312500000), (19137644399/10000000000), (-9250000000/100472633079), 2⟩],
   (-196377305878122124190282872010259/747064607824017431600000000000000)⟩

theorem checked8 : input8.check 16 strip297Cell8 strip297Box1.domain := by decide +kernel

def input9 : CountLeafInput :=
  ⟨(51/64),
   [],
   [⟨6, (99/280), (149/420), (-1/2), (-153308993/312500000), (19137644399/10000000000), (-9250000000/100472633079), 2⟩],
   [⟨6, (99/280), (149/420), 0, (303662063/10000000000), (19137644399/10000000000), (680000000000000000000/4018905324001004726331), 2⟩],
   (3531505111523029067/10708351929730125000)⟩

theorem checked9 : input9.check 16 strip297Cell9 strip297Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip297Box1.domain 16)
  | 8 => some ⟨strip297Cell8, input8.certify checked8⟩
  | 9 => some ⟨strip297Cell9, input9.certify checked9⟩
  | _ => none

theorem covers1 : strip297Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step16.Leaves.Strip297
