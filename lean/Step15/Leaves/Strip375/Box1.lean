module

public import Step15.CountPlacement.Strip375

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip375

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input2 : CountLeafInput :=
  ⟨(13/16),
   [(3/2)],
   [⟨7, (25/56), (47/105), (-1/2), (-2509864161/5000000000), (19258358023/10000000000), (-5000000000000000000000/44936168712268133422297), 2⟩],
   [⟨7, (25/56), (47/105), 0, (129603557/10000000000), (19258358023/10000000000), (31250000000000000000/210638290881172017339), 2⟩],
   (75960080000/154107763611)⟩

theorem checked2 : input2.check 15 strip375Cell2 strip375Box1.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(13/16),
   [0],
   [⟨7, (25/56), (47/105), 0, (129603557/10000000000), (19258358023/10000000000), (31250000000000000000/210638290881172017339), 2⟩],
   [⟨7, (25/56), (47/105), (1/2), (1015716827/2000000000), (19258358023/10000000000), (85937500000000000000/210638290881172017339), 3⟩],
   (8848236366074570367/16052892042812500000)⟩

theorem checked3 : input3.check 15 strip375Cell3 strip375Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip375Box1.domain 15)
  | 2 => some ⟨strip375Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip375Cell3, input3.certify checked3⟩
  | _ => none

theorem covers1 : strip375Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step15.Leaves.Strip375
