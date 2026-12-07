module

public import Step16.Cover.Strip265

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip265Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(53/168), (19/60)⟩, ⟨(-3/4), (-1/2)⟩, strip265From0.certified 0 (by decide +kernel)⟩

def strip265Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(53/168), (19/60)⟩, ⟨(-1/2), 0⟩, strip265From0.certified 1 (by decide +kernel)⟩

def strip265Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(53/168), (19/60)⟩, ⟨(-1/2), (-1/4)⟩, strip265From0.certified 2 (by decide +kernel)⟩

def strip265Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(53/168), (19/60)⟩, ⟨(-1/4), 0⟩, strip265From0.certified 3 (by decide +kernel)⟩

def strip265Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(53/168), (19/60)⟩, ⟨0, (1/16)⟩, strip265From0.certified 4 (by decide +kernel)⟩

def strip265Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(53/168), (177/560)⟩, ⟨(1/16), (1/8)⟩, strip265From0.certified 5 (by decide +kernel)⟩

def strip265Cell6 : CountRectangle :=
  ⟨6, 5, ⟨(177/560), (19/60)⟩, ⟨(1/16), (1/8)⟩, strip265From0.certified 6 (by decide +kernel)⟩

def strip265Cell7 : CountRectangle :=
  ⟨7, 5, ⟨(53/168), (177/560)⟩, ⟨(1/8), (3/16)⟩, strip265From0.certified 7 (by decide +kernel)⟩

def strip265Cell8 : CountRectangle :=
  ⟨8, 5, ⟨(177/560), (19/60)⟩, ⟨(1/8), (3/16)⟩, strip265From0.certified 8 (by decide +kernel)⟩

def strip265Cell9 : CountRectangle :=
  ⟨9, 6, ⟨(53/168), (19/60)⟩, ⟨(-13/16), (-3/4)⟩, strip265From0.certified 9 (by decide +kernel)⟩

def strip265Cell10 : CountRectangle :=
  ⟨10, 5, ⟨(53/168), (19/60)⟩, ⟨0, (1/2)⟩, strip265From0.certified 10 (by decide +kernel)⟩

def strip265Cell11 : CountRectangle :=
  ⟨11, 6, ⟨(53/168), (19/60)⟩, ⟨(-1/2), 0⟩, strip265From0.certified 11 (by decide +kernel)⟩

def strip265Box0 : CountCover :=
  ⟨⟨⟨(53/168), (19/60)⟩, ⟨(-10069/6250), (-3839/5000)⟩, (16609/100000), (11263/12500), (22049/50000), (68157/100000), (16609/100000), (11949/100000), (367853960076069054855299772901175009657369196357208871849055521/302199819874863875419878157144171195460729423796508800000000000), ⟨(4647052439/10000000000), (1190508069/2500000000)⟩, ⟨(-11987225746761/15625000000000), (-17840034313321/50000000000000)⟩⟩,
   [⟨⟨(53/168), (19/60)⟩, [strip265Cell0, strip265Cell1]⟩]⟩

theorem strip265Box0_checked : strip265Box0.check 16 = true := by decide +kernel

def strip265Box1 : CountCover :=
  ⟨⟨⟨(53/168), (19/60)⟩, ⟨(-76781/100000), (36433/100000)⟩, (19567/100000), (88243/100000), (23097/50000), (8749/12500), (19567/100000), (7111/50000), (26091115223677966725356696187821918838297467679628734858810793/21449310845018889757959340435084500662021965602121650000000000), ⟨(4647052439/10000000000), (1195351057/2500000000)⟩, ⟨(-91780249507517/250000000000000), (43550225059681/250000000000000)⟩⟩,
   [⟨⟨(53/168), (177/560)⟩, [strip265Cell2, strip265Cell3, strip265Cell4, strip265Cell5, strip265Cell7, strip265Cell9]⟩,
    ⟨⟨(177/560), (19/60)⟩, [strip265Cell2, strip265Cell3, strip265Cell4, strip265Cell6, strip265Cell8, strip265Cell9]⟩]⟩

theorem strip265Box1_checked : strip265Box1.check 16 = true := by decide +kernel

def strip265Box2 : CountCover :=
  ⟨⟨⟨(53/168), (19/60)⟩, ⟨(2277/6250), (125539/100000)⟩, (12337/100000), (18519/20000), (1983/5000), (63539/100000), (12337/100000), (8997/100000), (121937070917/100000000000), ⟨(4647052439/10000000000), (2366957509/5000000000)⟩, ⟨(10581338403603/62500000000000), (297145478722351/500000000000000)⟩⟩,
   [⟨⟨(53/168), (19/60)⟩, [strip265Cell10, strip265Cell11]⟩]⟩

theorem strip265Box2_checked : strip265Box2.check 16 = true := by decide +kernel

def strip265Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip265Box0, strip265Box0_checked⟩,
   ⟨strip265Box1, strip265Box1_checked⟩,
   ⟨strip265Box2, strip265Box2_checked⟩]

end Sharp.Step16.CountPlacement
