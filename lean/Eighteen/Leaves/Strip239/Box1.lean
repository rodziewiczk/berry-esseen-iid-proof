module

public import Eighteen.CountPlacement.Strip239

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Eighteen.Leaves.Strip239

open Sharp.Eighteen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input7 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨5, (239/840), (2/7), (-1/2), (-1182421637/2500000000), (383325939/200000000), (-2500000000000000000000/7453559924130519624509), 2⟩],
   [⟨5, (239/840), (2/7), 0, (215137119/10000000000), (383325939/200000000), (-5000000000000000000000/67082039317174676620581), 2⟩],
   (-9243233950080635673308964773397533673/38316945612586209523750000000000000000)⟩

theorem checked7 : input7.check 18 strip239Cell7 strip239Box1.domain := by decide +kernel

def input8 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨5, (239/840), (2/7), 0, (215137119/10000000000), (383325939/200000000), (-5000000000000000000000/67082039317174676620581), 2⟩],
   [⟨5, (239/840), (2/7), (1/4), (2743126821/10000000000), (383325939/200000000), (6250000000000000000/111803398886732884023), 2⟩],
   (3619274400000/12961619522413)⟩

theorem checked8 : input8.check 18 strip239Cell8 strip239Box1.domain := by decide +kernel

def input9 : CountLeafInput :=
  ⟨(7/8),
   [0],
   [⟨5, (239/840), (2/7), (1/4), (2743126821/10000000000), (383325939/200000000), (6250000000000000000/111803398886732884023), 2⟩],
   [⟨5, (239/840), (2/7), (1/2), (5252776233/10000000000), (383325939/200000000), (62500000000000000000/335410196660198652069), 2⟩],
   (26288317320602711031/81010122015081250000)⟩

theorem checked9 : input9.check 18 strip239Cell9 strip239Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip239Box1.domain 18)
  | 7 => some ⟨strip239Cell7, input7.certify checked7⟩
  | 8 => some ⟨strip239Cell8, input8.certify checked8⟩
  | 9 => some ⟨strip239Cell9, input9.certify checked9⟩
  | _ => none

theorem covers1 : strip239Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Eighteen.Leaves.Strip239
