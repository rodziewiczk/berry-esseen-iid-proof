module

public import Seventeen.Cover.Strip253

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip253Cell0 : CountRectangle :=
  ⟨0, 4, ⟨(253/840), (127/420)⟩, ⟨(1/4), (1/2)⟩, strip253From0.certified 0 (by decide +kernel)⟩

def strip253Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(253/840), (127/420)⟩, ⟨(-1/2), 0⟩, strip253From0.certified 1 (by decide +kernel)⟩

def strip253Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(253/840), (127/420)⟩, ⟨(-1/2), 0⟩, strip253From0.certified 2 (by decide +kernel)⟩

def strip253Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(253/840), (127/420)⟩, ⟨0, (1/8)⟩, strip253From0.certified 3 (by decide +kernel)⟩

def strip253Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(253/840), (127/420)⟩, ⟨(1/8), (3/16)⟩, strip253From0.certified 4 (by decide +kernel)⟩

def strip253Cell5 : CountRectangle :=
  ⟨5, 6, ⟨(253/840), (127/420)⟩, ⟨(-13/16), (-3/4)⟩, strip253From0.certified 5 (by decide +kernel)⟩

def strip253Cell6 : CountRectangle :=
  ⟨6, 6, ⟨(253/840), (127/420)⟩, ⟨(-3/4), (-1/2)⟩, strip253From0.certified 6 (by decide +kernel)⟩

def strip253Cell7 : CountRectangle :=
  ⟨7, 5, ⟨(253/840), (127/420)⟩, ⟨0, (1/2)⟩, strip253From0.certified 7 (by decide +kernel)⟩

def strip253Cell8 : CountRectangle :=
  ⟨8, 6, ⟨(253/840), (127/420)⟩, ⟨(-1/2), 0⟩, strip253From0.certified 8 (by decide +kernel)⟩

def strip253Box0 : CountCover :=
  ⟨⟨⟨(253/840), (127/420)⟩, ⟨(-40213/25000), (-75731/100000)⟩, (739/5000), (91923/100000), (4217/10000), (8391/12500), (739/5000), (10083/100000), (4021630653057741219491331730257554419145606929238149/3208229083321422278462653938743257723772400000000000), ⟨(4587752971/10000000000), (1171646357/2500000000)⟩, ⟨(-47115414954041/62500000000000), (-347435120246801/1000000000000000)⟩⟩,
   [⟨⟨(253/840), (127/420)⟩, [strip253Cell0, strip253Cell1]⟩]⟩

theorem strip253Box0_checked : strip253Box0.check 17 = true := by decide +kernel

def strip253Box1 : CountCover :=
  ⟨⟨⟨(253/840), (127/420)⟩, ⟨(-18933/25000), (35401/100000)⟩, (17999/100000), (22533/25000), (44391/100000), (68783/100000), (17999/100000), (6143/50000), (18325652642032771032310313751285590892071606276672933617889519/14643614531411738872924720988110195003493247750248550000000000), ⟨(4587752971/10000000000), (4706743663/10000000000)⟩, ⟨(-89112777771579/250000000000000), (166623432413863/1000000000000000)⟩⟩,
   [⟨⟨(253/840), (127/420)⟩, [strip253Cell2, strip253Cell3, strip253Cell4, strip253Cell5, strip253Cell6]⟩]⟩

theorem strip253Box1_checked : strip253Box1.check 17 = true := by decide +kernel

def strip253Box2 : CountCover :=
  ⟨⟨⟨(253/840), (127/420)⟩, ⟨(177/500), (62251/50000)⟩, (11439/100000), (1171/1250), (38613/100000), (63659/100000), (11439/100000), (1581/20000), (980943701242325334135456494949887938173253496329681/780960013501075891698141642978925376710537500000000), ⟨(4587752971/10000000000), (2332785543/5000000000)⟩, ⟨(812032275867/5000000000000), (145218232837293/250000000000000)⟩⟩,
   [⟨⟨(253/840), (127/420)⟩, [strip253Cell7, strip253Cell8]⟩]⟩

theorem strip253Box2_checked : strip253Box2.check 17 = true := by decide +kernel

def strip253Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip253Box0, strip253Box0_checked⟩,
   ⟨strip253Box1, strip253Box1_checked⟩,
   ⟨strip253Box2, strip253Box2_checked⟩]

end Sharp.Seventeen.CountPlacement
