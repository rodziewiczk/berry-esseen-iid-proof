module

public import Step15.Cover.Strip346

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip346Cell0 : CountRectangle :=
  ⟨0, 6, ⟨(173/420), (347/840)⟩, ⟨(-1/2), 0⟩, strip346From0.certified 0 (by decide +kernel)⟩

def strip346Cell1 : CountRectangle :=
  ⟨1, 6, ⟨(173/420), (347/840)⟩, ⟨0, (1/2)⟩, strip346From0.certified 1 (by decide +kernel)⟩

def strip346Cell2 : CountRectangle :=
  ⟨2, 6, ⟨(173/420), (347/840)⟩, ⟨0, (1/2)⟩, strip346From0.certified 2 (by decide +kernel)⟩

def strip346Cell3 : CountRectangle :=
  ⟨3, 7, ⟨(173/420), (347/840)⟩, ⟨(-1/2), 0⟩, strip346From0.certified 3 (by decide +kernel)⟩

def strip346Box0 : CountCover :=
  ⟨⟨⟨(173/420), (347/840)⟩, ⟨(-30109/25000), (41541/100000)⟩, (7407/100000), (23623/25000), (34583/100000), (9371/20000), (7257/100000), (7407/100000), (2929171370291/2800000000000), ⟨(246089023/500000000), (4973786911/10000000000)⟩, ⟨(-149755750103299/250000000000000), (206616082069851/1000000000000000)⟩⟩,
   [⟨⟨(173/420), (347/840)⟩, [strip346Cell0, strip346Cell1]⟩]⟩

theorem strip346Box0_checked : strip346Box0.check 15 = true := by decide +kernel

def strip346Box1 : CountCover :=
  ⟨⟨⟨(173/420), (347/840)⟩, ⟨(2077/5000), (8243/10000)⟩, (409/10000), (96861/100000), (6219/20000), (5349/12500), (1/25), (409/10000), (2929171370291/2800000000000), ⟨(246089023/500000000), (990301427/2000000000)⟩, ⟨(511126900771/2500000000000), (8163054662761/20000000000000)⟩⟩,
   [⟨⟨(173/420), (347/840)⟩, [strip346Cell2, strip346Cell3]⟩]⟩

theorem strip346Box1_checked : strip346Box1.check 15 = true := by decide +kernel

def strip346Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip346Box0, strip346Box0_checked⟩,
   ⟨strip346Box1, strip346Box1_checked⟩]

end Sharp.Step15.CountPlacement
