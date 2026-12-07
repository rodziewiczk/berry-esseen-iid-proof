module

public import Step15.CountPlacement.Strip227

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip227

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input47 : CountLeafInput :=
  ⟨(5/8),
   [(3/2)],
   [⟨5, (227/840), (13/48), (-25/32), (-3327396471/5000000000), (17211157961/10000000000), (48828125000000000000/537848686306358501013), 2⟩],
   [⟨5, (227/840), (13/48), (-3/4), (-6266035683/10000000000), (17211157961/10000000000), (19531250000000000000/179282895435452833671), 2⟩],
   (55294470000000/123589110672101)⟩

theorem checked47 : input47.check 15 strip227Cell47 strip227Box5.domain := by decide +kernel

def input48 : CountLeafInput :=
  ⟨(5/8),
   [(3/2)],
   [⟨5, (13/48), (19/70), (-25/32), (-1669720501/2500000000), (17223026827/10000000000), (21484375000000000000/251169141237458793741), 2⟩],
   [⟨5, (13/48), (19/70), (-3/4), (-6291296931/10000000000), (17223026827/10000000000), (78125000000000000000/753507423712376381223), 2⟩],
   (43086600000/101098767679)⟩

theorem checked48 : input48.check 15 strip227Cell48 strip227Box5.domain := by decide +kernel

def input49 : CountLeafInput :=
  ⟨(5/8),
   [(5/4)],
   [⟨5, (227/840), (19/70), (-3/4), (-3195456297/5000000000), (17223026827/10000000000), (78125000000000000000/753507423712376381223), 2⟩],
   [⟨5, (227/840), (19/70), (-1/2), (-3318177961/10000000000), (17223026827/10000000000), (62500000000000000000/251169141237458793741), 3⟩],
   (125669250000000/123589110672101)⟩

theorem checked49 : input49.check 15 strip227Cell49 strip227Box5.domain := by decide +kernel

def input50 : CountLeafInput :=
  ⟨(5/8),
   [(3/2)],
   [⟨5, (227/840), (19/70), (-1/2), (-3318177961/10000000000), (17223026827/10000000000), (62500000000000000000/251169141237458793741), 3⟩],
   [⟨5, (227/840), (19/70), 0, (2431406997/10000000000), (17223026827/10000000000), (406250000000000000000/753507423712376381223), 4⟩],
   (127023450646608888309/77243194170063125000)⟩

theorem checked50 : input50.check 15 strip227Cell50 strip227Box5.domain := by decide +kernel

def lookup5 : ℕ → Option (CertifiedRectangle strip227Box5.domain 15)
  | 47 => some ⟨strip227Cell47, input47.certify checked47⟩
  | 48 => some ⟨strip227Cell48, input48.certify checked48⟩
  | 49 => some ⟨strip227Cell49, input49.certify checked49⟩
  | 50 => some ⟨strip227Cell50, input50.certify checked50⟩
  | _ => none

theorem covers5 : strip227Box5.checkLeaves lookup5 := by decide +kernel

end Sharp.Step15.Leaves.Strip227
