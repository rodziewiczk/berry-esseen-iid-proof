module

public import Step15.Cover.Strip301

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip301Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(43/120), (151/420)⟩, ⟨(-1/2), 0⟩, strip301From0.certified 0 (by decide +kernel)⟩

def strip301Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(43/120), (151/420)⟩, ⟨0, (1/2)⟩, strip301From0.certified 1 (by decide +kernel)⟩

def strip301Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(43/120), (448009130342779/1250000000000000)⟩, ⟨(-1/2), 0⟩, strip301From0.certified 2 (by decide +kernel)⟩

def strip301Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(43/120), (151/420)⟩, ⟨0, (1/8)⟩, strip301From0.certified 3 (by decide +kernel)⟩

def strip301Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(43/120), (201/560)⟩, ⟨(1/8), (5/32)⟩, strip301From0.certified 4 (by decide +kernel)⟩

def strip301Cell5 : CountRectangle :=
  ⟨5, 6, ⟨(43/120), (201/560)⟩, ⟨(-27/32), (-13/16)⟩, strip301From0.certified 5 (by decide +kernel)⟩

def strip301Cell6 : CountRectangle :=
  ⟨6, 5, ⟨(201/560), (151/420)⟩, ⟨(1/8), (5/32)⟩, strip301From0.certified 6 (by decide +kernel)⟩

def strip301Cell7 : CountRectangle :=
  ⟨7, 6, ⟨(201/560), (151/420)⟩, ⟨(-27/32), (-13/16)⟩, strip301From0.certified 7 (by decide +kernel)⟩

def strip301Cell8 : CountRectangle :=
  ⟨8, 6, ⟨(43/120), (151/420)⟩, ⟨(-13/16), (-3/4)⟩, strip301From0.certified 8 (by decide +kernel)⟩

def strip301Cell9 : CountRectangle :=
  ⟨9, 6, ⟨(43/120), (151/420)⟩, ⟨(-3/4), (-1/2)⟩, strip301From0.certified 9 (by decide +kernel)⟩

def strip301Cell10 : CountRectangle :=
  ⟨10, 6, ⟨(43/120), (151/420)⟩, ⟨(-1/2), 0⟩, strip301From0.certified 10 (by decide +kernel)⟩

def strip301Cell11 : CountRectangle :=
  ⟨11, 6, ⟨(43/120), (151/420)⟩, ⟨(-1/2), 0⟩, strip301From0.certified 11 (by decide +kernel)⟩

def strip301Box0 : CountCover :=
  ⟨⟨⟨(43/120), (151/420)⟩, ⟨(-148273/100000), (-76753/100000)⟩, (11721/100000), (22971/25000), (9679/25000), (58009/100000), (11721/100000), (5013/50000), (168632359199/150000000000), ⟨(239755373/500000000), (4879348727/10000000000)⟩, ⟨(-723475673798471/1000000000000000), (-18401944143869/50000000000000)⟩⟩,
   [⟨⟨(43/120), (151/420)⟩, [strip301Cell0, strip301Cell1]⟩]⟩

theorem strip301Box0_checked : strip301Box0.check 15 = true := by decide +kernel

def strip301Box1 : CountCover :=
  ⟨⟨⟨(43/120), (151/420)⟩, ⟨(-38377/50000), (40427/100000)⟩, (14779/100000), (89781/100000), (20441/50000), (15217/25000), (14779/100000), (3141/25000), (168632359199/150000000000), ⟨(239755373/500000000), (2450097481/5000000000)⟩, ⟨(-94027391028337/250000000000000), (99050090864387/500000000000000)⟩⟩,
   [⟨⟨(43/120), (448009130342779/1250000000000000)⟩, [strip301Cell2, strip301Cell3, strip301Cell4, strip301Cell5, strip301Cell8, strip301Cell9, strip301Cell10]⟩,
    ⟨⟨(448009130342779/1250000000000000), (201/560)⟩, [strip301Cell3, strip301Cell4, strip301Cell5, strip301Cell8, strip301Cell9, strip301Cell10]⟩,
    ⟨⟨(201/560), (151/420)⟩, [strip301Cell3, strip301Cell6, strip301Cell7, strip301Cell8, strip301Cell9, strip301Cell10]⟩]⟩

theorem strip301Box1_checked : strip301Box1.check 15 = true := by decide +kernel

def strip301Box2 : CountCover :=
  ⟨⟨⟨(43/120), (151/420)⟩, ⟨(20213/50000), (106617/100000)⟩, (1057/12500), (94059/100000), (439/1250), (54371/100000), (1057/12500), (7313/100000), (168632359199/150000000000), ⟨(239755373/500000000), (2428496311/5000000000)⟩, ⟨(4846175354449/25000000000000), (258918991189887/500000000000000)⟩⟩,
   [⟨⟨(43/120), (151/420)⟩, [strip301Cell11]⟩]⟩

theorem strip301Box2_checked : strip301Box2.check 15 = true := by decide +kernel

def strip301Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip301Box0, strip301Box0_checked⟩,
   ⟨strip301Box1, strip301Box1_checked⟩,
   ⟨strip301Box2, strip301Box2_checked⟩]

end Sharp.Step15.CountPlacement
