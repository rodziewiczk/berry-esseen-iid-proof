module

public import Step15.CountPlacement.Strip252

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip252

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input53 : CountLeafInput :=
  ⟨(23/32),
   [],
   [⟨5, (3/10), (253/840), (-1/2), (-4468394263/10000000000), (8884145427/5000000000), (-1250000000000000000000/124378035972362800816979), 2⟩],
   [⟨5, (3/10), (253/840), 0, (911507491/10000000000), (8884145427/5000000000), (29296875000000000000/107967045138459894541), 3⟩],
   (49868750000/48117044787)⟩

theorem checked53 : input53.check 15 strip252Cell53 strip252Box6.domain := by decide +kernel

def input54 : CountLeafInput :=
  ⟨(23/32),
   [],
   [⟨5, (3/10), (253/840), 0, (911507491/10000000000), (8884145427/5000000000), (29296875000000000000/107967045138459894541), 3⟩],
   [⟨5, (3/10), (253/840), (1/2), (5886906491/10000000000), (8884145427/5000000000), (48828125000000000000/88336673295103550079), 4⟩],
   (20970993780337217/13747727082000000)⟩

theorem checked54 : input54.check 15 strip252Cell54 strip252Box6.domain := by decide +kernel

def lookup6 : ℕ → Option (CertifiedRectangle strip252Box6.domain 15)
  | 53 => some ⟨strip252Cell53, input53.certify checked53⟩
  | 54 => some ⟨strip252Cell54, input54.certify checked54⟩
  | _ => none

theorem covers6 : strip252Box6.checkLeaves lookup6 := by decide +kernel

end Sharp.Step15.Leaves.Strip252
