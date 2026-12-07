module

public import Step16.Cover.Strip260

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip260Cell0 : CountRectangle :=
  ⟨0, 4, ⟨(13/42), (247792283397119/800000000000000)⟩, ⟨(1/8), (3/16)⟩, strip260From0.certified 0 (by decide +kernel)⟩

def strip260Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(13/42), (87/280)⟩, ⟨(-13/16), (-3/4)⟩, strip260From0.certified 1 (by decide +kernel)⟩

def strip260Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(13/42), (87/280)⟩, ⟨(-3/4), (-1/2)⟩, strip260From0.certified 2 (by decide +kernel)⟩

def strip260Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(13/42), (87/280)⟩, ⟨(-1/2), 0⟩, strip260From0.certified 3 (by decide +kernel)⟩

def strip260Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(13/42), (87/280)⟩, ⟨(-1/2), (-1/4)⟩, strip260From0.certified 4 (by decide +kernel)⟩

def strip260Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(13/42), (87/280)⟩, ⟨(-1/4), 0⟩, strip260From0.certified 5 (by decide +kernel)⟩

def strip260Cell6 : CountRectangle :=
  ⟨6, 5, ⟨(13/42), (87/280)⟩, ⟨0, (1/8)⟩, strip260From0.certified 6 (by decide +kernel)⟩

def strip260Cell7 : CountRectangle :=
  ⟨7, 5, ⟨(13/42), (87/280)⟩, ⟨(1/8), (3/16)⟩, strip260From0.certified 7 (by decide +kernel)⟩

def strip260Cell8 : CountRectangle :=
  ⟨8, 5, ⟨(13/42), (87/280)⟩, ⟨0, (1/4)⟩, strip260From0.certified 8 (by decide +kernel)⟩

def strip260Cell9 : CountRectangle :=
  ⟨9, 5, ⟨(13/42), (87/280)⟩, ⟨(1/4), (1/2)⟩, strip260From0.certified 9 (by decide +kernel)⟩

def strip260Cell10 : CountRectangle :=
  ⟨10, 6, ⟨(13/42), (87/280)⟩, ⟨(-1/2), 0⟩, strip260From0.certified 10 (by decide +kernel)⟩

def strip260Box0 : CountCover :=
  ⟨⟨⟨(13/42), (87/280)⟩, ⟨(-16203/10000), (-3839/5000)⟩, (17111/100000), (44963/50000), (44961/100000), (34777/50000), (17111/100000), (6001/50000), (13543736944715008328781742554677007800595592638184772632725833/11008562283885209758979394533291134581759883364516730000000000), ⟨(2311486647/5000000000), (2370998173/5000000000)⟩, ⟨(-38417283397119/50000000000000), (-8873797237833/25000000000000)⟩⟩,
   [⟨⟨(13/42), (247792283397119/800000000000000)⟩, [strip260Cell0, strip260Cell1, strip260Cell2, strip260Cell3]⟩,
    ⟨⟨(247792283397119/800000000000000), (87/280)⟩, [strip260Cell1, strip260Cell2, strip260Cell3]⟩]⟩

theorem strip260Box0_checked : strip260Box0.check 16 = true := by decide +kernel

def strip260Box1 : CountCover :=
  ⟨⟨⟨(13/42), (87/280)⟩, ⟨(-76781/100000), (36433/100000)⟩, (20433/100000), (10981/12500), (47439/100000), (35791/50000), (20433/100000), (3619/25000), (58640796763937179741925835942533938764404998261085344329139/47724865991375255369228951211383009810449245533340000000000), ⟨(2311486647/5000000000), (2381919097/5000000000)⟩, ⟨(-182886130186757/500000000000000), (86780458461001/500000000000000)⟩⟩,
   [⟨⟨(13/42), (87/280)⟩, [strip260Cell4, strip260Cell5, strip260Cell6, strip260Cell7]⟩]⟩

theorem strip260Box1_checked : strip260Box1.check 16 = true := by decide +kernel

def strip260Box2 : CountCover :=
  ⟨⟨⟨(13/42), (87/280)⟩, ⟨(2277/6250), (65117/50000)⟩, (6669/50000), (23029/25000), (1283/3125), (4093/6250), (6669/50000), (2361/25000), (10306281706852510399202048310924833881383478616701/8356252840963457969201980297840690757310000000000), ⟨(2311486647/5000000000), (94341331/200000000)⟩, ⟨(5263255095219/31250000000000), (6143224450727/10000000000000)⟩⟩,
   [⟨⟨(13/42), (87/280)⟩, [strip260Cell8, strip260Cell9, strip260Cell10]⟩]⟩

theorem strip260Box2_checked : strip260Box2.check 16 = true := by decide +kernel

def strip260Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip260Box0, strip260Box0_checked⟩,
   ⟨strip260Box1, strip260Box1_checked⟩,
   ⟨strip260Box2, strip260Box2_checked⟩]

end Sharp.Step16.CountPlacement
