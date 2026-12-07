module

public import Step16.Cover.Strip257

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip257Cell0 : CountRectangle :=
  ⟨0, 4, ⟨(257/840), (38276869566063/125000000000000)⟩, ⟨0, (1/8)⟩, strip257From0.certified 0 (by decide +kernel)⟩

def strip257Cell1 : CountRectangle :=
  ⟨1, 4, ⟨(257/840), (43/140)⟩, ⟨(1/8), (3/16)⟩, strip257From0.certified 1 (by decide +kernel)⟩

def strip257Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(257/840), (43/140)⟩, ⟨(-13/16), (-3/4)⟩, strip257From0.certified 2 (by decide +kernel)⟩

def strip257Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(257/840), (43/140)⟩, ⟨(-3/4), (-1/2)⟩, strip257From0.certified 3 (by decide +kernel)⟩

def strip257Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(257/840), (43/140)⟩, ⟨(-1/2), 0⟩, strip257From0.certified 4 (by decide +kernel)⟩

def strip257Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(257/840), (43/140)⟩, ⟨(-1/2), (-1/4)⟩, strip257From0.certified 5 (by decide +kernel)⟩

def strip257Cell6 : CountRectangle :=
  ⟨6, 5, ⟨(257/840), (43/140)⟩, ⟨(-1/4), 0⟩, strip257From0.certified 6 (by decide +kernel)⟩

def strip257Cell7 : CountRectangle :=
  ⟨7, 5, ⟨(257/840), (43/140)⟩, ⟨0, (1/8)⟩, strip257From0.certified 7 (by decide +kernel)⟩

def strip257Cell8 : CountRectangle :=
  ⟨8, 5, ⟨(257/840), (43/140)⟩, ⟨0, (1/4)⟩, strip257From0.certified 8 (by decide +kernel)⟩

def strip257Cell9 : CountRectangle :=
  ⟨9, 5, ⟨(257/840), (43/140)⟩, ⟨(1/4), (1/2)⟩, strip257From0.certified 9 (by decide +kernel)⟩

def strip257Cell10 : CountRectangle :=
  ⟨10, 6, ⟨(257/840), (43/140)⟩, ⟨(-1/2), 0⟩, strip257From0.certified 10 (by decide +kernel)⟩

def strip257Box0 : CountCover :=
  ⟨⟨⟨(257/840), (43/140)⟩, ⟨(-5116/3125), (-3839/5000)⟩, (1097/6250), (17947/20000), (22859/50000), (70581/100000), (1097/6250), (607/5000), (30233481020703678426619176746849140284786254823117677169069/24412886706984234583318260801961640492781728063037500000000), ⟨(4608096369/10000000000), (4730498097/10000000000)⟩, ⟨(-6050307066063/7812500000000), (-17690481960591/50000000000000)⟩⟩,
   [⟨⟨(257/840), (38276869566063/125000000000000)⟩, [strip257Cell0, strip257Cell1, strip257Cell2, strip257Cell3, strip257Cell4]⟩,
    ⟨⟨(38276869566063/125000000000000), (43/140)⟩, [strip257Cell1, strip257Cell2, strip257Cell3, strip257Cell4]⟩]⟩

theorem strip257Box0_checked : strip257Box0.check 16 = true := by decide +kernel

def strip257Box1 : CountCover :=
  ⟨⟨⟨(257/840), (43/140)⟩, ⟨(-76781/100000), (36433/100000)⟩, (20849/100000), (43833/50000), (48153/100000), (72539/100000), (20849/100000), (2923/20000), (239013861653443214394521694350871623262436573198841444278183/193236944880166839069547148288946926777734831480700000000000), ⟨(4608096369/10000000000), (2376114199/5000000000)⟩, ⟨(-182440424313419/500000000000000), (86568968612167/500000000000000)⟩⟩,
   [⟨⟨(257/840), (43/140)⟩, [strip257Cell5, strip257Cell6, strip257Cell7]⟩]⟩

theorem strip257Box1_checked : strip257Box1.check 16 = true := by decide +kernel

def strip257Box2 : CountCover :=
  ⟨⟨⟨(257/840), (43/140)⟩, ⟨(2277/6250), (133627/100000)⟩, (14079/100000), (91751/100000), (1681/4000), (6673/10000), (14079/100000), (4903/50000), (24587087429532779804045882522531442943584242110111631/19804825565974625027533745800697025070507900000000000), ⟨(4608096369/10000000000), (470749931/1000000000)⟩, ⟨(10492635432213/62500000000000), (62904901029737/100000000000000)⟩⟩,
   [⟨⟨(257/840), (43/140)⟩, [strip257Cell8, strip257Cell9, strip257Cell10]⟩]⟩

theorem strip257Box2_checked : strip257Box2.check 16 = true := by decide +kernel

def strip257Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip257Box0, strip257Box0_checked⟩,
   ⟨strip257Box1, strip257Box1_checked⟩,
   ⟨strip257Box2, strip257Box2_checked⟩]

end Sharp.Step16.CountPlacement
