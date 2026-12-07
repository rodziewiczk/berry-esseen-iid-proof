module

public import Step16.CountPlacement.Strip220

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip220

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input5 : CountLeafInput :=
  ⟨(21/32),
   [(5/4)],
   [⟨5, (11/42), (21/80), (-11/16), (-5745449657/10000000000), (17599715907/10000000000), (1125000000000000000000/17599715908004399928977), 2⟩],
   [⟨5, (11/42), (21/80), (-5/8), (-5004860951/10000000000), (17599715907/10000000000), (1750000000000000000000/17599715908004399928977), 2⟩],
   (5236218750/12090954667)⟩

theorem checked5 : input5.check 16 strip220Cell5 strip220Box1.domain := by decide +kernel

def input6 : CountLeafInput :=
  ⟨(21/32),
   [(5/4)],
   [⟨5, (21/80), (221/840), (-11/16), (-721068487/1250000000), (2201568383/1250000000), (10812500000000000000000/184931744172046232936043), 2⟩],
   [⟨5, (21/80), (221/840), (-5/8), (-2515005139/5000000000), (2201568383/1250000000), (17375000000000000000000/184931744172046232936043), 2⟩],
   (19947500000/48674214297)⟩

theorem checked6 : input6.check 16 strip220Cell6 strip220Box1.domain := by decide +kernel

def input7 : CountLeafInput :=
  ⟨(21/32),
   [(3/2)],
   [⟨5, (11/42), (221/840), (-5/8), (-1026267339/2000000000), (2201568383/1250000000), (17375000000000000000000/184931744172046232936043), 2⟩],
   [⟨5, (11/42), (221/840), (-1/2), (-3658908797/10000000000), (2201568383/1250000000), (30500000000000000000000/184931744172046232936043), 2⟩],
   (272283375000/374819594677)⟩

theorem checked7 : input7.check 16 strip220Cell7 strip220Box1.domain := by decide +kernel

def input8 : CountLeafInput :=
  ⟨(21/32),
   [(3/2)],
   [⟨5, (11/42), (221/840), (-1/2), (-3658908797/10000000000), (2201568383/1250000000), (30500000000000000000000/184931744172046232936043), 2⟩],
   [⟨5, (11/42), (221/840), (-1/4), (-193114921/2500000000), (2201568383/1250000000), (56750000000000000000000/184931744172046232936043), 3⟩],
   (492204562500/374819594677)⟩

theorem checked8 : input8.check 16 strip220Cell8 strip220Box1.domain := by decide +kernel

def input9 : CountLeafInput :=
  ⟨(21/32),
   [2],
   [⟨5, (11/42), (221/840), (-1/4), (-193114921/2500000000), (2201568383/1250000000), (56750000000000000000000/184931744172046232936043), 3⟩],
   [⟨5, (11/42), (221/840), 0, (99069483/500000000), (2201568383/1250000000), (83000000000000000000000/184931744172046232936043), 3⟩],
   (1200455248617381243123/749639189354000000000)⟩

theorem checked9 : input9.check 16 strip220Cell9 strip220Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip220Box1.domain 16)
  | 5 => some ⟨strip220Cell5, input5.certify checked5⟩
  | 6 => some ⟨strip220Cell6, input6.certify checked6⟩
  | 7 => some ⟨strip220Cell7, input7.certify checked7⟩
  | 8 => some ⟨strip220Cell8, input8.certify checked8⟩
  | 9 => some ⟨strip220Cell9, input9.certify checked9⟩
  | _ => none

theorem covers1 : strip220Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step16.Leaves.Strip220
