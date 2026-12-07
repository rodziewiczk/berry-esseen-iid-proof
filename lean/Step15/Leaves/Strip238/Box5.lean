module

public import Step15.CountPlacement.Strip238

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip238

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input29 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨4, (17/60), (239/840), (-1/4), (-1123235367/5000000000), (4368602587/2500000000), (-725000000000000000000/2446417448264326163683), 2⟩],
   [⟨4, (17/60), (239/840), 0, (224721723/10000000000), (4368602587/2500000000), (-375000000000000000000/2446417448264326163683), 2⟩],
   (-153412519050527023605481170342387759/322230553073155650371093750000000000)⟩

theorem checked29 : input29.check 15 strip238Cell29 strip238Box5.domain := by decide +kernel

def input30 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨4, (17/60), (239/840), 0, (224721723/10000000000), (4368602587/2500000000), (-375000000000000000000/2446417448264326163683), 2⟩],
   [⟨4, (17/60), (239/840), (1/8), (296448229/2000000000), (4368602587/2500000000), (-200000000000000000000/2446417448264326163683), 2⟩],
   (-5740493741202395070776979/13198563453876455439200000)⟩

theorem checked30 : input30.check 15 strip238Cell30 strip238Box5.domain := by decide +kernel

def lookup5 : ℕ → Option (CertifiedRectangle strip238Box5.domain 15)
  | 29 => some ⟨strip238Cell29, input29.certify checked29⟩
  | 30 => some ⟨strip238Cell30, input30.certify checked30⟩
  | _ => none

theorem covers5 : strip238Box5.checkLeaves lookup5 := by decide +kernel

end Sharp.Step15.Leaves.Strip238
