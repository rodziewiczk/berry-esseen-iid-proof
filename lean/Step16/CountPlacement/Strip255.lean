module

public import Step16.Cover.Strip255

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip255Cell0 : CountRectangle :=
  ⟨0, 4, ⟨(17/56), (32/105)⟩, ⟨0, (1/8)⟩, strip255From0.certified 0 (by decide +kernel)⟩

def strip255Cell1 : CountRectangle :=
  ⟨1, 4, ⟨(17/56), (73/240)⟩, ⟨(1/8), (3/16)⟩, strip255From0.certified 1 (by decide +kernel)⟩

def strip255Cell2 : CountRectangle :=
  ⟨2, 4, ⟨(73/240), (32/105)⟩, ⟨(1/8), (3/16)⟩, strip255From0.certified 2 (by decide +kernel)⟩

def strip255Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(17/56), (32/105)⟩, ⟨(-13/16), (-3/4)⟩, strip255From0.certified 3 (by decide +kernel)⟩

def strip255Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(17/56), (32/105)⟩, ⟨(-3/4), (-1/2)⟩, strip255From0.certified 4 (by decide +kernel)⟩

def strip255Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(17/56), (32/105)⟩, ⟨(-1/2), 0⟩, strip255From0.certified 5 (by decide +kernel)⟩

def strip255Cell6 : CountRectangle :=
  ⟨6, 5, ⟨(17/56), (608360481442647/2000000000000000)⟩, ⟨(-3/4), (-1/2)⟩, strip255From0.certified 6 (by decide +kernel)⟩

def strip255Cell7 : CountRectangle :=
  ⟨7, 5, ⟨(17/56), (32/105)⟩, ⟨(-1/2), (-3/8)⟩, strip255From0.certified 7 (by decide +kernel)⟩

def strip255Cell8 : CountRectangle :=
  ⟨8, 5, ⟨(17/56), (32/105)⟩, ⟨(-3/8), (-1/4)⟩, strip255From0.certified 8 (by decide +kernel)⟩

def strip255Cell9 : CountRectangle :=
  ⟨9, 5, ⟨(17/56), (32/105)⟩, ⟨(-1/4), 0⟩, strip255From0.certified 9 (by decide +kernel)⟩

def strip255Cell10 : CountRectangle :=
  ⟨10, 5, ⟨(17/56), (32/105)⟩, ⟨0, (1/8)⟩, strip255From0.certified 10 (by decide +kernel)⟩

def strip255Cell11 : CountRectangle :=
  ⟨11, 5, ⟨(17/56), (32/105)⟩, ⟨0, (1/4)⟩, strip255From0.certified 11 (by decide +kernel)⟩

def strip255Cell12 : CountRectangle :=
  ⟨12, 5, ⟨(17/56), (32/105)⟩, ⟨(1/4), (1/2)⟩, strip255From0.certified 12 (by decide +kernel)⟩

def strip255Cell13 : CountRectangle :=
  ⟨13, 6, ⟨(607308306112667/2000000000000000), (32/105)⟩, ⟨(-1/2), 0⟩, strip255From0.certified 13 (by decide +kernel)⟩

def strip255Box0 : CountCover :=
  ⟨⟨⟨(17/56), (32/105)⟩, ⟨(-82537/50000), (-77291/100000)⟩, (2281/12500), (89359/100000), (23297/50000), (71761/100000), (2281/12500), (12553/100000), (2068483576946790571246224814668845759549017436577539485859887/1662887705842085887343284856094658812110105502242400000000000), ⟨(4597997567/10000000000), (2362663149/5000000000)⟩, ⟨(-195007128329013/250000000000000), (-355383829950997/1000000000000000)⟩⟩,
   [⟨⟨(17/56), (73/240)⟩, [strip255Cell0, strip255Cell1, strip255Cell3, strip255Cell4, strip255Cell5]⟩,
    ⟨⟨(73/240), (32/105)⟩, [strip255Cell0, strip255Cell2, strip255Cell3, strip255Cell4, strip255Cell5]⟩]⟩

theorem strip255Box0_checked : strip255Box0.check 16 = true := by decide +kernel

def strip255Box1 : CountCover :=
  ⟨⟨⟨(17/56), (32/105)⟩, ⟨(-19323/25000), (36093/100000)⟩, (21491/100000), (5457/6250), (12279/25000), (36833/50000), (21491/100000), (7493/50000), (296569997536308404535941725083507033902178870393079464521/238738243353861500600507176603063833329113948200000000000), ⟨(4597997567/10000000000), (2373362389/5000000000)⟩, ⟨(-45860481442647/125000000000000), (85661768706177/500000000000000)⟩⟩,
   [⟨⟨(17/56), (608360481442647/2000000000000000)⟩, [strip255Cell6, strip255Cell7, strip255Cell8, strip255Cell9, strip255Cell10]⟩,
    ⟨⟨(608360481442647/2000000000000000), (32/105)⟩, [strip255Cell7, strip255Cell8, strip255Cell9, strip255Cell10]⟩]⟩

theorem strip255Box1_checked : strip255Box1.check 16 = true := by decide +kernel

def strip255Box2 : CountCover :=
  ⟨⟨⟨(17/56), (32/105)⟩, ⟨(9023/25000), (136437/100000)⟩, (14737/100000), (91419/100000), (42947/100000), (33883/50000), (14737/100000), (10131/100000), (232847023607811977009856023663118003799224459012971/186767639704117214204758255563109637232168750000000), ⟨(4597997567/10000000000), (587756209/1250000000)⟩, ⟨(41487732047041/250000000000000), (80191693887333/125000000000000)⟩⟩,
   [⟨⟨(17/56), (607308306112667/2000000000000000)⟩, [strip255Cell11, strip255Cell12]⟩,
    ⟨⟨(607308306112667/2000000000000000), (32/105)⟩, [strip255Cell11, strip255Cell12, strip255Cell13]⟩]⟩

theorem strip255Box2_checked : strip255Box2.check 16 = true := by decide +kernel

def strip255Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip255Box0, strip255Box0_checked⟩,
   ⟨strip255Box1, strip255Box1_checked⟩,
   ⟨strip255Box2, strip255Box2_checked⟩]

end Sharp.Step16.CountPlacement
