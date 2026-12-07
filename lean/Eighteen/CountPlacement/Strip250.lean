module

public import Eighteen.Cover.Strip250

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip250Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(25/84), (670578627232561/2250000000000000)⟩, ⟨(-3/4), (-1/2)⟩, strip250From0.certified 0 (by decide +kernel)⟩

def strip250Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(25/84), (251/840)⟩, ⟨(-1/2), (-3/8)⟩, strip250From0.certified 1 (by decide +kernel)⟩

def strip250Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(25/84), (251/840)⟩, ⟨(-3/8), (-1/4)⟩, strip250From0.certified 2 (by decide +kernel)⟩

def strip250Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(25/84), (251/840)⟩, ⟨(-1/4), 0⟩, strip250From0.certified 3 (by decide +kernel)⟩

def strip250Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(25/84), (167/560)⟩, ⟨0, (1/16)⟩, strip250From0.certified 4 (by decide +kernel)⟩

def strip250Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(167/560), (251/840)⟩, ⟨0, (1/16)⟩, strip250From0.certified 5 (by decide +kernel)⟩

def strip250Cell6 : CountRectangle :=
  ⟨6, 5, ⟨(25/84), (251/840)⟩, ⟨0, (1/8)⟩, strip250From0.certified 6 (by decide +kernel)⟩

def strip250Cell7 : CountRectangle :=
  ⟨7, 5, ⟨(25/84), (167/560)⟩, ⟨(1/8), (3/16)⟩, strip250From0.certified 7 (by decide +kernel)⟩

def strip250Cell8 : CountRectangle :=
  ⟨8, 5, ⟨(167/560), (251/840)⟩, ⟨(1/8), (3/16)⟩, strip250From0.certified 8 (by decide +kernel)⟩

def strip250Cell9 : CountRectangle :=
  ⟨9, 6, ⟨(25/84), (251/840)⟩, ⟨(-13/16), (-3/4)⟩, strip250From0.certified 9 (by decide +kernel)⟩

def strip250Cell10 : CountRectangle :=
  ⟨10, 5, ⟨(25/84), (251/840)⟩, ⟨(1/4), (1/2)⟩, strip250From0.certified 10 (by decide +kernel)⟩

def strip250Cell11 : CountRectangle :=
  ⟨11, 6, ⟨(25/84), (251/840)⟩, ⟨(-1/2), 0⟩, strip250From0.certified 11 (by decide +kernel)⟩

def strip250Cell12 : CountRectangle :=
  ⟨12, 6, ⟨(25/84), (251/840)⟩, ⟨(-1/2), 0⟩, strip250From0.certified 12 (by decide +kernel)⟩

def strip250Box0 : CountCover :=
  ⟨⟨⟨(25/84), (251/840)⟩, ⟨(-183641/100000), (-4719/6250)⟩, (10939/50000), (22197/25000), (47809/100000), (36399/50000), (10939/50000), (14487/100000), (120706236562961982487121638771257986480971561967072035592754683/96108926098797775828029335198108143934984464573095240000000000), ⟨(1143027641/2500000000), (588532121/1250000000)⟩, ⟨(-108078627232561/125000000000000), (-5393947437879/15625000000000)⟩⟩,
   [⟨⟨(25/84), (670578627232561/2250000000000000)⟩, [strip250Cell0, strip250Cell1, strip250Cell2, strip250Cell3, strip250Cell4]⟩,
    ⟨⟨(670578627232561/2250000000000000), (167/560)⟩, [strip250Cell1, strip250Cell2, strip250Cell3, strip250Cell4]⟩,
    ⟨⟨(167/560), (251/840)⟩, [strip250Cell1, strip250Cell2, strip250Cell3, strip250Cell5]⟩]⟩

theorem strip250Box0_checked : strip250Box0.check 18 = true := by decide +kernel

def strip250Box1 : CountCover :=
  ⟨⟨⟨(25/84), (251/840)⟩, ⟨(-15101/20000), (32631/100000)⟩, (3173/20000), (22957/25000), (41599/100000), (13247/20000), (3173/20000), (427/4000), (118811209358766269528996751066907150953765119843228843975221/94082162436706362096253058353126324686244090469880000000000), ⟨(1143027641/2500000000), (4672646801/10000000000)⟩, ⟨(-70561639341901/200000000000000), (152473137763431/1000000000000000)⟩⟩,
   [⟨⟨(25/84), (167/560)⟩, [strip250Cell6, strip250Cell7, strip250Cell9, strip250Cell10, strip250Cell11]⟩,
    ⟨⟨(167/560), (251/840)⟩, [strip250Cell6, strip250Cell8, strip250Cell9, strip250Cell10, strip250Cell11]⟩]⟩

theorem strip250Box1_checked : strip250Box1.check 18 = true := by decide +kernel

def strip250Box2 : CountCover :=
  ⟨⟨⟨(25/84), (251/840)⟩, ⟨(3263/10000), (120733/100000)⟩, (1279/12500), (4733/5000), (36883/100000), (62323/100000), (1279/12500), (7017/100000), (1778261938762209036759867846076443296869021476765371/1403875524770903389705865361870917363614380000000000), ⟨(1143027641/2500000000), (463903909/1000000000)⟩, ⟨(3729699192583/25000000000000), (56008510645297/100000000000000)⟩⟩,
   [⟨⟨(25/84), (251/840)⟩, [strip250Cell12]⟩]⟩

theorem strip250Box2_checked : strip250Box2.check 18 = true := by decide +kernel

def strip250Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip250Box0, strip250Box0_checked⟩,
   ⟨strip250Box1, strip250Box1_checked⟩,
   ⟨strip250Box2, strip250Box2_checked⟩]

end Sharp.Eighteen.CountPlacement
