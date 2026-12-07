module

public import Step16.Cover.Strip229

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip229Cell0 : CountRectangle :=
  ⟨0, 4, ⟨(229/840), (23/84)⟩, ⟨(-1/2), (-3/8)⟩, strip229From0.certified 0 (by decide +kernel)⟩

def strip229Cell1 : CountRectangle :=
  ⟨1, 4, ⟨(229/840), (23/84)⟩, ⟨(-3/8), (-5/16)⟩, strip229From0.certified 1 (by decide +kernel)⟩

def strip229Cell2 : CountRectangle :=
  ⟨2, 4, ⟨(229/840), (23/84)⟩, ⟨(-5/16), (-1/4)⟩, strip229From0.certified 2 (by decide +kernel)⟩

def strip229Cell3 : CountRectangle :=
  ⟨3, 4, ⟨(229/840), (23/84)⟩, ⟨(-1/4), 0⟩, strip229From0.certified 3 (by decide +kernel)⟩

def strip229Cell4 : CountRectangle :=
  ⟨4, 4, ⟨(229/840), (23/84)⟩, ⟨0, (1/16)⟩, strip229From0.certified 4 (by decide +kernel)⟩

def strip229Cell5 : CountRectangle :=
  ⟨5, 4, ⟨(229/840), (2183334569604433/8000000000000000)⟩, ⟨(-1/2), 0⟩, strip229From0.certified 5 (by decide +kernel)⟩

def strip229Cell6 : CountRectangle :=
  ⟨6, 4, ⟨(229/840), (23/84)⟩, ⟨0, (1/4)⟩, strip229From0.certified 6 (by decide +kernel)⟩

def strip229Cell7 : CountRectangle :=
  ⟨7, 4, ⟨(229/840), (23/84)⟩, ⟨(1/4), (1/2)⟩, strip229From0.certified 7 (by decide +kernel)⟩

def strip229Cell8 : CountRectangle :=
  ⟨8, 5, ⟨(229/840), (23/84)⟩, ⟨(-1/2), 0⟩, strip229From0.certified 8 (by decide +kernel)⟩

def strip229Cell9 : CountRectangle :=
  ⟨9, 4, ⟨(229/840), (1092399637990231/4000000000000000)⟩, ⟨(-1/2), 0⟩, strip229From0.certified 9 (by decide +kernel)⟩

def strip229Cell10 : CountRectangle :=
  ⟨10, 4, ⟨(229/840), (23/84)⟩, ⟨0, (1/8)⟩, strip229From0.certified 10 (by decide +kernel)⟩

def strip229Cell11 : CountRectangle :=
  ⟨11, 4, ⟨(229/840), (153/560)⟩, ⟨(1/8), (3/16)⟩, strip229From0.certified 11 (by decide +kernel)⟩

def strip229Cell12 : CountRectangle :=
  ⟨12, 4, ⟨(153/560), (23/84)⟩, ⟨(1/8), (3/16)⟩, strip229From0.certified 12 (by decide +kernel)⟩

def strip229Cell13 : CountRectangle :=
  ⟨13, 5, ⟨(229/840), (131/480)⟩, ⟨(-13/16), (-25/32)⟩, strip229From0.certified 13 (by decide +kernel)⟩

def strip229Cell14 : CountRectangle :=
  ⟨14, 5, ⟨(131/480), (153/560)⟩, ⟨(-13/16), (-25/32)⟩, strip229From0.certified 14 (by decide +kernel)⟩

def strip229Cell15 : CountRectangle :=
  ⟨15, 5, ⟨(229/840), (153/560)⟩, ⟨(-25/32), (-3/4)⟩, strip229From0.certified 15 (by decide +kernel)⟩

def strip229Cell16 : CountRectangle :=
  ⟨16, 5, ⟨(153/560), (919/3360)⟩, ⟨(-13/16), (-25/32)⟩, strip229From16.certified 0 (by decide +kernel)⟩

def strip229Cell17 : CountRectangle :=
  ⟨17, 5, ⟨(919/3360), (23/84)⟩, ⟨(-13/16), (-25/32)⟩, strip229From16.certified 1 (by decide +kernel)⟩

def strip229Cell18 : CountRectangle :=
  ⟨18, 5, ⟨(153/560), (23/84)⟩, ⟨(-25/32), (-3/4)⟩, strip229From16.certified 2 (by decide +kernel)⟩

def strip229Cell19 : CountRectangle :=
  ⟨19, 5, ⟨(229/840), (23/84)⟩, ⟨(-3/4), (-1/2)⟩, strip229From16.certified 3 (by decide +kernel)⟩

def strip229Cell20 : CountRectangle :=
  ⟨20, 5, ⟨(229/840), (23/84)⟩, ⟨(-1/2), 0⟩, strip229From16.certified 4 (by decide +kernel)⟩

def strip229Cell21 : CountRectangle :=
  ⟨21, 5, ⟨(229/840), (23/84)⟩, ⟨(-1/2), (-1/4)⟩, strip229From16.certified 5 (by decide +kernel)⟩

def strip229Cell22 : CountRectangle :=
  ⟨22, 5, ⟨(229/840), (23/84)⟩, ⟨(-1/4), 0⟩, strip229From16.certified 6 (by decide +kernel)⟩

def strip229Cell23 : CountRectangle :=
  ⟨23, 5, ⟨(229/840), (23/84)⟩, ⟨0, (1/2)⟩, strip229From16.certified 7 (by decide +kernel)⟩

def strip229Box0 : CountCover :=
  ⟨⟨⟨(229/840), (23/84)⟩, ⟨(-34473/20000), (-80313/100000)⟩, (24307/100000), (3453/4000), (28341/50000), (5257/6250), (24307/100000), (14971/100000), (3535798820362288081674606530255859036002608866391/2684386901510806518132189905317662060179250000000), ⟨(278316579/625000000), (4626334873/10000000000)⟩, ⟨(-159483642076929/200000000000000), (-22352439409227/62500000000000)⟩⟩,
   [⟨⟨(229/840), (23/84)⟩, [strip229Cell0, strip229Cell1, strip229Cell2, strip229Cell3, strip229Cell4]⟩]⟩

theorem strip229Box0_checked : strip229Box0.check 16 = true := by decide +kernel

def strip229Box1 : CountCover :=
  ⟨⟨⟨(229/840), (23/84)⟩, ⟨(-40157/50000), (17039/50000)⟩, (1919/12500), (91479/100000), (44373/100000), (69431/100000), (1919/12500), (9389/100000), (39955862420036440313533682047075548848085561466323051058603931/29947274818007629835443963444630097535211655180123388000000000), ⟨(278316579/625000000), (4565444869/10000000000)⟩, ⟨(-183334569604433/500000000000000), (77790615122891/500000000000000)⟩⟩,
   [⟨⟨(229/840), (2183334569604433/8000000000000000)⟩, [strip229Cell5, strip229Cell6, strip229Cell7, strip229Cell8]⟩,
    ⟨⟨(2183334569604433/8000000000000000), (23/84)⟩, [strip229Cell6, strip229Cell7, strip229Cell8]⟩]⟩

theorem strip229Box1_checked : strip229Box1.check 16 = true := by decide +kernel

def strip229Box2 : CountCover :=
  ⟨⟨⟨(229/840), (23/84)⟩, ⟨(-40157/50000), (17039/50000)⟩, (10351/50000), (88487/100000), (3083/6250), (37203/50000), (10351/50000), (627/5000), (1573712516591274839738683383938329084811746253142263926399457327/1188531081637551821405273905511648434883134748382696096000000000), ⟨(278316579/625000000), (2300959683/5000000000)⟩, ⟨(-92399637990231/250000000000000), (39206052038637/250000000000000)⟩⟩,
   [⟨⟨(229/840), (131/480)⟩, [strip229Cell9, strip229Cell10, strip229Cell11, strip229Cell13, strip229Cell15, strip229Cell19, strip229Cell20]⟩,
    ⟨⟨(131/480), (1092399637990231/4000000000000000)⟩, [strip229Cell9, strip229Cell10, strip229Cell11, strip229Cell14, strip229Cell15, strip229Cell19, strip229Cell20]⟩,
    ⟨⟨(1092399637990231/4000000000000000), (153/560)⟩, [strip229Cell10, strip229Cell11, strip229Cell14, strip229Cell15, strip229Cell19, strip229Cell20]⟩,
    ⟨⟨(153/560), (919/3360)⟩, [strip229Cell10, strip229Cell12, strip229Cell16, strip229Cell18, strip229Cell19, strip229Cell20]⟩,
    ⟨⟨(919/3360), (23/84)⟩, [strip229Cell10, strip229Cell12, strip229Cell17, strip229Cell18, strip229Cell19, strip229Cell20]⟩]⟩

theorem strip229Box2_checked : strip229Box2.check 16 = true := by decide +kernel

def strip229Box3 : CountCover :=
  ⟨⟨⟨(229/840), (23/84)⟩, ⟨(34077/100000), (37117/25000)⟩, (651/2500), (85191/100000), (29109/50000), (10677/12500), (651/2500), (81/500), (3742158985832496712644847829152752869196594997083/2846215222252493120302769629987562058644000000000), ⟨(278316579/625000000), (4638026181/10000000000)⟩, ⟨(9484194062583/62500000000000), (172149617760177/250000000000000)⟩⟩,
   [⟨⟨(229/840), (23/84)⟩, [strip229Cell21, strip229Cell22, strip229Cell23]⟩]⟩

theorem strip229Box3_checked : strip229Box3.check 16 = true := by decide +kernel

def strip229Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip229Box0, strip229Box0_checked⟩,
   ⟨strip229Box1, strip229Box1_checked⟩,
   ⟨strip229Box2, strip229Box2_checked⟩,
   ⟨strip229Box3, strip229Box3_checked⟩]

end Sharp.Step16.CountPlacement
