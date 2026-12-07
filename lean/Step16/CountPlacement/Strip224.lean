module

public import Step16.Cover.Strip224

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip224Cell0 : CountRectangle :=
  ⟨0, 4, ⟨(4/15), (15/56)⟩, ⟨(-3/4), (-1/2)⟩, strip224From0.certified 0 (by decide +kernel)⟩

def strip224Cell1 : CountRectangle :=
  ⟨1, 4, ⟨(4/15), (15/56)⟩, ⟨(-1/2), 0⟩, strip224From0.certified 1 (by decide +kernel)⟩

def strip224Cell2 : CountRectangle :=
  ⟨2, 4, ⟨(4/15), (15/56)⟩, ⟨(-3/4), (-1/2)⟩, strip224From0.certified 2 (by decide +kernel)⟩

def strip224Cell3 : CountRectangle :=
  ⟨3, 4, ⟨(4/15), (15/56)⟩, ⟨(-1/2), (-3/8)⟩, strip224From0.certified 3 (by decide +kernel)⟩

def strip224Cell4 : CountRectangle :=
  ⟨4, 4, ⟨(4/15), (15/56)⟩, ⟨(-3/8), (-1/4)⟩, strip224From0.certified 4 (by decide +kernel)⟩

def strip224Cell5 : CountRectangle :=
  ⟨5, 4, ⟨(4/15), (15/56)⟩, ⟨(-1/4), 0⟩, strip224From0.certified 5 (by decide +kernel)⟩

def strip224Cell6 : CountRectangle :=
  ⟨6, 4, ⟨(4/15), (15/56)⟩, ⟨(-1/2), 0⟩, strip224From0.certified 6 (by decide +kernel)⟩

def strip224Cell7 : CountRectangle :=
  ⟨7, 4, ⟨(4/15), (15/56)⟩, ⟨0, (1/4)⟩, strip224From0.certified 7 (by decide +kernel)⟩

def strip224Cell8 : CountRectangle :=
  ⟨8, 4, ⟨(4/15), (15/56)⟩, ⟨(1/4), (1/2)⟩, strip224From0.certified 8 (by decide +kernel)⟩

def strip224Cell9 : CountRectangle :=
  ⟨9, 4, ⟨(4/15), (15/56)⟩, ⟨(-1/2), 0⟩, strip224From0.certified 9 (by decide +kernel)⟩

def strip224Cell10 : CountRectangle :=
  ⟨10, 4, ⟨(4/15), (15/56)⟩, ⟨0, (1/8)⟩, strip224From0.certified 10 (by decide +kernel)⟩

def strip224Cell11 : CountRectangle :=
  ⟨11, 4, ⟨(4/15), (15/56)⟩, ⟨(1/8), (3/16)⟩, strip224From0.certified 11 (by decide +kernel)⟩

def strip224Cell12 : CountRectangle :=
  ⟨12, 5, ⟨(4/15), (15/56)⟩, ⟨(-13/16), (-3/4)⟩, strip224From0.certified 12 (by decide +kernel)⟩

def strip224Cell13 : CountRectangle :=
  ⟨13, 5, ⟨(4/15), (15/56)⟩, ⟨(-3/4), (-1/2)⟩, strip224From0.certified 13 (by decide +kernel)⟩

def strip224Cell14 : CountRectangle :=
  ⟨14, 5, ⟨(4/15), (15/56)⟩, ⟨(-5/8), (-1/2)⟩, strip224From0.certified 14 (by decide +kernel)⟩

def strip224Cell15 : CountRectangle :=
  ⟨15, 5, ⟨(4/15), (15/56)⟩, ⟨(-1/2), (-1/4)⟩, strip224From0.certified 15 (by decide +kernel)⟩

def strip224Cell16 : CountRectangle :=
  ⟨16, 5, ⟨(4/15), (15/56)⟩, ⟨(-1/4), 0⟩, strip224From16.certified 0 (by decide +kernel)⟩

def strip224Box0 : CountCover :=
  ⟨⟨⟨(4/15), (15/56)⟩, ⟨(-21699/12500), (-40411/50000)⟩, (3809/20000), (89513/100000), (6519/12500), (16007/20000), (3809/20000), (11729/100000), (201658259958757019339132886739585683827718085085162201141/149539133262476836983924396647545361708436724909200000000), ⟨(4422166387/10000000000), (912168447/2000000000)⟩, ⟨(-19793143131453/25000000000000), (-178704165865057/500000000000000)⟩⟩,
   [⟨⟨(4/15), (15/56)⟩, [strip224Cell0, strip224Cell1]⟩]⟩

theorem strip224Box0_checked : strip224Box0.check 16 = true := by decide +kernel

def strip224Box1 : CountCover :=
  ⟨⟨⟨(4/15), (15/56)⟩, ⟨(-34473/20000), (-40411/50000)⟩, (2787/12500), (87753/100000), (55179/100000), (82689/100000), (2787/12500), (13161/100000), (620600771196425227852029921705516226864896912899/464144791099257366177703268411908789703600000000), ⟨(4422166387/10000000000), (114576583/250000000)⟩, ⟨(-3949798545759/5000000000000), (-178704165865057/500000000000000)⟩⟩,
   [⟨⟨(4/15), (15/56)⟩, [strip224Cell2, strip224Cell3, strip224Cell4, strip224Cell5]⟩]⟩

theorem strip224Box1_checked : strip224Box1.check 16 = true := by decide +kernel

def strip224Box2 : CountCover :=
  ⟨⟨⟨(4/15), (15/56)⟩, ⟨(-80823/100000), (33739/100000)⟩, (1089/6250), (2261/2500), (9409/20000), (35999/50000), (1089/6250), (10353/100000), (13016397153441674435657549200288292592680108269404906023709/9646076906902321407877425310372287217218109548980800000000), ⟨(4422166387/10000000000), (4549721903/10000000000)⟩, ⟨(-367722173366169/1000000000000000), (153503067285317/1000000000000000)⟩⟩,
   [⟨⟨(4/15), (15/56)⟩, [strip224Cell6, strip224Cell7, strip224Cell8]⟩]⟩

theorem strip224Box2_checked : strip224Box2.check 16 = true := by decide +kernel

def strip224Box3 : CountCover :=
  ⟨⟨⟨(4/15), (15/56)⟩, ⟨(-80823/100000), (33739/100000)⟩, (19767/100000), (89259/100000), (10531/25000), (36597/50000), (19767/100000), (11537/100000), (12961/9600), ⟨(4422166387/10000000000), (2282893279/5000000000)⟩, ⟨(-184510283488617/500000000000000), (77022536340181/500000000000000)⟩⟩,
   [⟨⟨(4/15), (15/56)⟩, [strip224Cell9, strip224Cell10, strip224Cell11, strip224Cell12, strip224Cell13]⟩]⟩

theorem strip224Box3_checked : strip224Box3.check 16 = true := by decide +kernel

def strip224Box4 : CountCover :=
  ⟨⟨⟨(4/15), (15/56)⟩, ⟨(16869/50000), (148299/100000)⟩, (26761/100000), (84899/100000), (14789/25000), (17263/20000), (26761/100000), (4051/25000), (607633538632757399811470544086418229654189227529/456881848402294335120111903345094162535600000000), ⟨(4422166387/10000000000), (4613407839/10000000000)⟩, ⟨(74597524782303/500000000000000), (684163769115861/1000000000000000)⟩⟩,
   [⟨⟨(4/15), (15/56)⟩, [strip224Cell14, strip224Cell15, strip224Cell16]⟩]⟩

theorem strip224Box4_checked : strip224Box4.check 16 = true := by decide +kernel

def strip224Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip224Box0, strip224Box0_checked⟩,
   ⟨strip224Box1, strip224Box1_checked⟩,
   ⟨strip224Box2, strip224Box2_checked⟩,
   ⟨strip224Box3, strip224Box3_checked⟩,
   ⟨strip224Box4, strip224Box4_checked⟩]

end Sharp.Step16.CountPlacement
