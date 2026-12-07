module

public import Step15.CountPlacement.Strip252

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip252

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input13 : CountLeafInput :=
  ⟨(61/64),
   [],
   [⟨4, (3/10), (101/336), (1/8), (1492717853/10000000000), (1109892681/625000000), (-26875000000000000000000/124307980256717737969223), 2⟩],
   [⟨4, (3/10), (101/336), (3/16), (2122378869/10000000000), (1109892681/625000000), (-22500000000000000000000/124307980256717737969223), 2⟩],
   (-71709180709534196343924682142359497/122137642328691646600000000000000000)⟩

theorem checked13 : input13.check 15 strip252Cell13 strip252Box2.domain := by decide +kernel

def input14 : CountLeafInput :=
  ⟨(61/64),
   [],
   [⟨4, (101/336), (253/840), (1/8), (1492554513/10000000000), (8884145427/5000000000), (-27500000000000000000000/124378035972362800816979), 2⟩],
   [⟨4, (101/336), (253/840), (3/16), (2122138721/10000000000), (8884145427/5000000000), (-23125000000000000000000/124378035972362800816979), 2⟩],
   (-854829362596314300867111190269074530779/1417774949385807388949218750000000000000)⟩

theorem checked14 : input14.check 15 strip252Cell14 strip252Box2.domain := by decide +kernel

def input15 : CountLeafInput :=
  ⟨(23/32),
   [1],
   [⟨5, (3/10), (253/840), (-13/16), (-3925819433/5000000000), (8884145427/5000000000), (-23125000000000000000000/124378035972362800816979), 2⟩],
   [⟨5, (3/10), (253/840), (-3/4), (-89755963/125000000), (8884145427/5000000000), (-18750000000000000000000/124378035972362800816979), 2⟩],
   (-252123716699218750/535212283399908751)⟩

theorem checked15 : input15.check 15 strip252Cell15 strip252Box2.domain := by decide +kernel

def input16 : CountLeafInput :=
  ⟨(23/32),
   [1],
   [⟨5, (3/10), (253/840), (-3/4), (-89755963/125000000), (8884145427/5000000000), (-18750000000000000000000/124378035972362800816979), 2⟩],
   [⟨5, (3/10), (253/840), (-1/2), (-4468394263/10000000000), (8884145427/5000000000), (-1250000000000000000000/124378035972362800816979), 2⟩],
   0⟩

theorem checked16 : input16.check 15 strip252Cell16 strip252Box2.domain := by decide +kernel

def input17 : CountLeafInput :=
  ⟨(23/32),
   [(7/4)],
   [⟨5, (3/10), (253/840), (-1/2), (-4468394263/10000000000), (8884145427/5000000000), (-1250000000000000000000/124378035972362800816979), 2⟩],
   [⟨5, (3/10), (253/840), 0, (911507491/10000000000), (8884145427/5000000000), (29296875000000000000/107967045138459894541), 3⟩],
   (244523655727230919/641560597160000000)⟩

theorem checked17 : input17.check 15 strip252Cell17 strip252Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip252Box2.domain 15)
  | 13 => some ⟨strip252Cell13, input13.certify checked13⟩
  | 14 => some ⟨strip252Cell14, input14.certify checked14⟩
  | 15 => some ⟨strip252Cell15, input15.certify checked15⟩
  | 16 => some ⟨strip252Cell16, input16.certify checked16⟩
  | 17 => some ⟨strip252Cell17, input17.certify checked17⟩
  | _ => none

theorem covers2 : strip252Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Step15.Leaves.Strip252
