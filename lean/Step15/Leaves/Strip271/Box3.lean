module

public import Step15.CountPlacement.Strip271

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip271

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input16 : CountLeafInput :=
  ⟨(13/16),
   [],
   [⟨5, (271/840), (34/105), 0, (35078797/1250000000), (18122786049/10000000000), (312500000000000000000/3964359448238713543971), 2⟩],
   [⟨5, (271/840), (34/105), (1/4), (2826586039/10000000000), (18122786049/10000000000), (859375000000000000000/3964359448238713543971), 3⟩],
   (9175850000000/11442014673289)⟩

theorem checked16 : input16.check 15 strip271Cell16 strip271Box3.domain := by decide +kernel

def input17 : CountLeafInput :=
  ⟨(13/16),
   [0],
   [⟨5, (271/840), (34/105), (1/4), (2826586039/10000000000), (18122786049/10000000000), (859375000000000000000/3964359448238713543971), 3⟩],
   [⟨5, (271/840), (34/105), (1/2), (5297652421/10000000000), (18122786049/10000000000), (156250000000000000000/440484383137634838219), 3⟩],
   (33352747911281673/26388410224375000)⟩

theorem checked17 : input17.check 15 strip271Cell17 strip271Box3.domain := by decide +kernel

def input18 : CountLeafInput :=
  ⟨(5/8),
   [1],
   [⟨6, (1213171724276989/3750000000000000), (34/105), (-1/2), (-1593247617/5000000000), (18122786049/10000000000), (156250000000000000000/440484383137634838219), 3⟩],
   [⟨6, (1213171724276989/3750000000000000), (34/105), 0, (630492033/2500000000), (18122786049/10000000000), (2500000000000000000000/3964359448238713543971), 4⟩],
   (3631578221232857162812500000000000000000/2879511065356595933004076233959479402517)⟩

theorem checked18 : input18.check 15 strip271Cell18 strip271Box3.domain := by decide +kernel

def lookup3 : ℕ → Option (CertifiedRectangle strip271Box3.domain 15)
  | 16 => some ⟨strip271Cell16, input16.certify checked16⟩
  | 17 => some ⟨strip271Cell17, input17.certify checked17⟩
  | 18 => some ⟨strip271Cell18, input18.certify checked18⟩
  | _ => none

theorem covers3 : strip271Box3.checkLeaves lookup3 := by decide +kernel

end Sharp.Step15.Leaves.Strip271
