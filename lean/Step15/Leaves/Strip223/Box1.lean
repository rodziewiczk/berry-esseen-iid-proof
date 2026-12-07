module

public import Step15.CountPlacement.Strip223

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip223

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input8 : CountLeafInput :=
  ⟨(13/16),
   [(5/4)],
   [⟨4, (223/840), (4/15), (-13/16), (-1503937971/2000000000), (4281744193/2500000000), (-8125000000000000000000/17126976771007379344109), 3⟩],
   [⟨4, (223/840), (4/15), (-3/4), (-6943443893/10000000000), (4281744193/2500000000), (-7500000000000000000000/17126976771007379344109), 3⟩],
   (-34473612030324333629738237791967214639/25427982837995289637750000000000000000)⟩

theorem checked8 : input8.check 15 strip223Cell8 strip223Box1.domain := by decide +kernel

def input9 : CountLeafInput :=
  ⟨(13/16),
   [(5/4)],
   [⟨4, (223/840), (4/15), (-3/4), (-6943443893/10000000000), (4281744193/2500000000), (-7500000000000000000000/17126976771007379344109), 3⟩],
   [⟨4, (223/840), (4/15), (-1/2), (-1138057187/2500000000), (4281744193/2500000000), (-5000000000000000000000/17126976771007379344109), 2⟩],
   (-3767455091756250000000/4170189185431227500591)⟩

theorem checked9 : input9.check 15 strip223Cell9 strip223Box1.domain := by decide +kernel

def input10 : CountLeafInput :=
  ⟨(13/16),
   [(3/2)],
   [⟨4, (223/840), (4/15), (-1/2), (-1138057187/2500000000), (4281744193/2500000000), (-5000000000000000000000/17126976771007379344109), 2⟩],
   [⟨4, (223/840), (4/15), (-1/4), (-2057101589/10000000000), (4281744193/2500000000), (-2500000000000000000000/17126976771007379344109), 2⟩],
   (-4216281160198897931127669/5957413122044610715130000)⟩

theorem checked10 : input10.check 15 strip223Cell10 strip223Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip223Box1.domain 15)
  | 8 => some ⟨strip223Cell8, input8.certify checked8⟩
  | 9 => some ⟨strip223Cell9, input9.certify checked9⟩
  | 10 => some ⟨strip223Cell10, input10.certify checked10⟩
  | _ => none

theorem covers1 : strip223Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step15.Leaves.Strip223
