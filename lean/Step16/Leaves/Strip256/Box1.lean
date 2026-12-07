module

public import Step16.CountPlacement.Strip256

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip256

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input6 : CountLeafInput :=
  ⟨(13/16),
   [1],
   [⟨5, (32/105), (257/840), (-1/2), (-4794924297/10000000000), (460809637/250000000), (-20750000000/96770023749), 2⟩],
   [⟨5, (32/105), (257/840), (-3/8), (-1765782767/5000000000), (460809637/250000000), (-14187500000/96770023749), 2⟩],
   (-84317167094582473338931968153605116089/184143514294551424160000000000000000000)⟩

theorem checked6 : input6.check 16 strip256Cell6 strip256Box1.domain := by decide +kernel

def input7 : CountLeafInput :=
  ⟨(13/16),
   [],
   [⟨5, (32/105), (257/840), (-3/8), (-1765782767/5000000000), (460809637/250000000), (-14187500000/96770023749), 2⟩],
   [⟨5, (32/105), (257/840), (-1/4), (-1127794051/5000000000), (460809637/250000000), (-7625000000/96770023749), 2⟩],
   (-68403959933326171875/294629622871282278656)⟩

theorem checked7 : input7.check 16 strip256Cell7 strip256Box1.domain := by decide +kernel

def input8 : CountLeafInput :=
  ⟨(13/16),
   [],
   [⟨5, (32/105), (257/840), (-1/4), (-1127794051/5000000000), (460809637/250000000), (-7625000000/96770023749), 2⟩],
   [⟨5, (32/105), (257/840), 0, (12431607/400000000), (460809637/250000000), (2200000000000000000000/38708009508009677002377), 2⟩],
   (56725703125/224015836424)⟩

theorem checked8 : input8.check 16 strip256Cell8 strip256Box1.domain := by decide +kernel

def input9 : CountLeafInput :=
  ⟨(13/16),
   [],
   [⟨5, (32/105), (257/840), 0, (12431607/400000000), (460809637/250000000), (2200000000000000000000/38708009508009677002377), 2⟩],
   [⟨5, (32/105), (257/840), (1/8), (397199977/2500000000), (460809637/250000000), (4825000000000000000000/38708009508009677002377), 2⟩],
   (25141868135547856749/71685067655680000000)⟩

theorem checked9 : input9.check 16 strip256Cell9 strip256Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip256Box1.domain 16)
  | 6 => some ⟨strip256Cell6, input6.certify checked6⟩
  | 7 => some ⟨strip256Cell7, input7.certify checked7⟩
  | 8 => some ⟨strip256Cell8, input8.certify checked8⟩
  | 9 => some ⟨strip256Cell9, input9.certify checked9⟩
  | _ => none

theorem covers1 : strip256Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step16.Leaves.Strip256
