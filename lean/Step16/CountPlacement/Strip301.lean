module

public import Step16.Cover.Strip301

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip301Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(43/120), (151/420)⟩, ⟨(-1/2), 0⟩, strip301From0.certified 0 (by decide +kernel)⟩

def strip301Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(43/120), (151/420)⟩, ⟨0, (1/4)⟩, strip301From0.certified 1 (by decide +kernel)⟩

def strip301Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(43/120), (151/420)⟩, ⟨(1/4), (1/2)⟩, strip301From0.certified 2 (by decide +kernel)⟩

def strip301Cell3 : CountRectangle :=
  ⟨3, 6, ⟨(43/120), (151/420)⟩, ⟨(-3/4), (-1/2)⟩, strip301From0.certified 3 (by decide +kernel)⟩

def strip301Cell4 : CountRectangle :=
  ⟨4, 6, ⟨(43/120), (151/420)⟩, ⟨(-1/2), 0⟩, strip301From0.certified 4 (by decide +kernel)⟩

def strip301Cell5 : CountRectangle :=
  ⟨5, 6, ⟨(43/120), (151/420)⟩, ⟨(-1/2), 0⟩, strip301From0.certified 5 (by decide +kernel)⟩

def strip301Cell6 : CountRectangle :=
  ⟨6, 6, ⟨(43/120), (151/420)⟩, ⟨0, (1/2)⟩, strip301From0.certified 6 (by decide +kernel)⟩

def strip301Cell7 : CountRectangle :=
  ⟨7, 6, ⟨(43/120), (151/420)⟩, ⟨(-1/2), 0⟩, strip301From0.certified 7 (by decide +kernel)⟩

def strip301Cell8 : CountRectangle :=
  ⟨8, 6, ⟨(43/120), (151/420)⟩, ⟨0, (1/2)⟩, strip301From0.certified 8 (by decide +kernel)⟩

def strip301Box0 : CountCover :=
  ⟨⟨⟨(43/120), (151/420)⟩, ⟨(-154489/100000), (-75421/100000)⟩, (2863/25000), (11577/12500), (9529/25000), (57197/100000), (2863/25000), (306/3125), (168632359199/150000000000), ⟨(239755373/500000000), (19490467/40000000)⟩, ⟨(-3011062756363/4000000000000), (-18082589987033/50000000000000)⟩⟩,
   [⟨⟨(43/120), (151/420)⟩, [strip301Cell0, strip301Cell1, strip301Cell2]⟩]⟩

theorem strip301Box0_checked : strip301Box0.check 16 = true := by decide +kernel

def strip301Box1 : CountCover :=
  ⟨⟨⟨(43/120), (151/420)⟩, ⟨(-37711/50000), (37339/100000)⟩, (14391/100000), (3627/4000), (3973/10000), (1487/2500), (14391/100000), (12281/100000), (168632359199/150000000000), ⟨(239755373/500000000), (305714337/625000000)⟩, ⟨(-11528793362607/31250000000000), (11415067629243/62500000000000)⟩⟩,
   [⟨⟨(43/120), (151/420)⟩, [strip301Cell3, strip301Cell4]⟩]⟩

theorem strip301Box1_checked : strip301Box1.check 16 = true := by decide +kernel

def strip301Box2 : CountCover :=
  ⟨⟨⟨(43/120), (151/420)⟩, ⟨(18669/50000), (20619/20000)⟩, (789/10000), (47379/50000), (33813/100000), (6617/12500), (789/10000), (6861/100000), (168632359199/150000000000), ⟨(239755373/500000000), (969943689/2000000000)⟩, ⟨(4475993058537/25000000000000), (19999268923491/40000000000000)⟩⟩,
   [⟨⟨(43/120), (151/420)⟩, [strip301Cell5, strip301Cell6]⟩]⟩

theorem strip301Box2_checked : strip301Box2.check 16 = true := by decide +kernel

def strip301Box3 : CountCover :=
  ⟨⟨⟨(43/120), (151/420)⟩, ⟨(18669/50000), (150099/100000)⟩, (21031/100000), (17319/20000), (57371/100000), (80773/100000), (21031/100000), (19/100), (42083/32000), ⟨(239755373/500000000), (2466834079/5000000000)⟩, ⟨(4475993058537/25000000000000), (370269328423821/500000000000000)⟩⟩,
   [⟨⟨(43/120), (151/420)⟩, [strip301Cell7, strip301Cell8]⟩]⟩

theorem strip301Box3_checked : strip301Box3.check 16 = true := by decide +kernel

def strip301Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip301Box0, strip301Box0_checked⟩,
   ⟨strip301Box1, strip301Box1_checked⟩,
   ⟨strip301Box2, strip301Box2_checked⟩,
   ⟨strip301Box3, strip301Box3_checked⟩]

end Sharp.Step16.CountPlacement
