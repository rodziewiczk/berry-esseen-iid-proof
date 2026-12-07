module

public import Step15.CountPlacement.Strip252

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip252

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input55 : CountLeafInput :=
  ⟨(23/32),
   [(3/2)],
   [⟨5, (3/10), (253/840), (-1/2), (-4468394263/10000000000), (8884145427/5000000000), (-1250000000000000000000/124378035972362800816979), 2⟩],
   [⟨5, (3/10), (253/840), (-1/4), (-14019841/80000000), (8884145427/5000000000), (126953125000000000000/971703406246139050869), 2⟩],
   (24934375000/48117044787)⟩

theorem checked55 : input55.check 15 strip252Cell55 strip252Box7.domain := by decide +kernel

def input56 : CountLeafInput :=
  ⟨(23/32),
   [],
   [⟨5, (3/10), (253/840), (-1/4), (-14019841/80000000), (8884145427/5000000000), (126953125000000000000/971703406246139050869), 2⟩],
   [⟨5, (3/10), (253/840), 0, (911507491/10000000000), (8884145427/5000000000), (29296875000000000000/107967045138459894541), 3⟩],
   (49868750000/48117044787)⟩

theorem checked56 : input56.check 15 strip252Cell56 strip252Box7.domain := by decide +kernel

def input57 : CountLeafInput :=
  ⟨(23/32),
   [],
   [⟨5, (3/10), (253/840), 0, (911507491/10000000000), (8884145427/5000000000), (29296875000000000000/107967045138459894541), 3⟩],
   [⟨5, (3/10), (253/840), (1/2), (5886906491/10000000000), (8884145427/5000000000), (48828125000000000000/88336673295103550079), 4⟩],
   (29771417011211803/19246817914800000)⟩

theorem checked57 : input57.check 15 strip252Cell57 strip252Box7.domain := by decide +kernel

def lookup7 : ℕ → Option (CertifiedRectangle strip252Box7.domain 15)
  | 55 => some ⟨strip252Cell55, input55.certify checked55⟩
  | 56 => some ⟨strip252Cell56, input56.certify checked56⟩
  | 57 => some ⟨strip252Cell57, input57.certify checked57⟩
  | _ => none

theorem covers7 : strip252Box7.checkLeaves lookup7 := by decide +kernel

end Sharp.Step15.Leaves.Strip252
