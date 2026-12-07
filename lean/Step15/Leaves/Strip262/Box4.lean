module

public import Step15.CountPlacement.Strip262

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip262

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input46 : CountLeafInput :=
  ⟨(49/64),
   [],
   [⟨5, (131/420), (263/840), (-1/4), (-416503849/2000000000), (4490266661/2500000000), (19531250000000000000/654830554707298482513), 2⟩],
   [⟨5, (131/420), (263/840), 0, (106795339/2000000000), (4490266661/2500000000), (332031250000000000000/1964491664121895447539), 2⟩],
   (4039368750000/6263922645269)⟩

theorem checked46 : input46.check 15 strip262Cell46 strip262Box4.domain := by decide +kernel

def input47 : CountLeafInput :=
  ⟨(49/64),
   [],
   [⟨5, (131/420), (263/840), 0, (106795339/2000000000), (4490266661/2500000000), (332031250000000000000/1964491664121895447539), 2⟩],
   [⟨5, (131/420), (263/840), (1/4), (617242921/2000000000), (4490266661/2500000000), (605468750000000000000/1964491664121895447539), 3⟩],
   (7181100000000/6263922645269)⟩

theorem checked47 : input47.check 15 strip262Cell47 strip262Box4.domain := by decide +kernel

def input48 : CountLeafInput :=
  ⟨(19/32),
   [1],
   [⟨6, (131/420), (263/840), (-3/4), (-5907808463/10000000000), (4490266661/2500000000), (605468750000000000000/1964491664121895447539), 3⟩],
   [⟨6, (131/420), (263/840), (-1/2), (-2665531219/10000000000), (4490266661/2500000000), (97656250000000000000/218276851569099494171), 3⟩],
   (3030893847752948667/2004455246486080000)⟩

theorem checked48 : input48.check 15 strip262Cell48 strip262Box4.domain := by decide +kernel

def lookup4 : ℕ → Option (CertifiedRectangle strip262Box4.domain 15)
  | 46 => some ⟨strip262Cell46, input46.certify checked46⟩
  | 47 => some ⟨strip262Cell47, input47.certify checked47⟩
  | 48 => some ⟨strip262Cell48, input48.certify checked48⟩
  | _ => none

theorem covers4 : strip262Box4.checkLeaves lookup4 := by decide +kernel

end Sharp.Step15.Leaves.Strip262
