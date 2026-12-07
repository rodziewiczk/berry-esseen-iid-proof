module

public import Step15.Cover.Strip304

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip304Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(38/105), (61/168)⟩, ⟨(-1/2), 0⟩, strip304From0.certified 0 (by decide +kernel)⟩

def strip304Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(38/105), (61/168)⟩, ⟨0, (1/2)⟩, strip304From0.certified 1 (by decide +kernel)⟩

def strip304Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(38/105), (61/168)⟩, ⟨0, (1/8)⟩, strip304From0.certified 2 (by decide +kernel)⟩

def strip304Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(38/105), (29/80)⟩, ⟨(1/8), (3/16)⟩, strip304From0.certified 3 (by decide +kernel)⟩

def strip304Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(29/80), (61/168)⟩, ⟨(1/8), (3/16)⟩, strip304From0.certified 4 (by decide +kernel)⟩

def strip304Cell5 : CountRectangle :=
  ⟨5, 6, ⟨(38/105), (61/168)⟩, ⟨(-13/16), (-3/4)⟩, strip304From0.certified 5 (by decide +kernel)⟩

def strip304Cell6 : CountRectangle :=
  ⟨6, 5, ⟨(38/105), (61/168)⟩, ⟨(1/4), (1/2)⟩, strip304From0.certified 6 (by decide +kernel)⟩

def strip304Cell7 : CountRectangle :=
  ⟨7, 6, ⟨(38/105), (61/168)⟩, ⟨(-1/2), 0⟩, strip304From0.certified 7 (by decide +kernel)⟩

def strip304Cell8 : CountRectangle :=
  ⟨8, 6, ⟨(38/105), (61/168)⟩, ⟨(-1/2), 0⟩, strip304From0.certified 8 (by decide +kernel)⟩

def strip304Box0 : CountCover :=
  ⟨⟨⟨(38/105), (61/168)⟩, ⟨(-148273/100000), (-76753/100000)⟩, (5637/50000), (92137/100000), (19099/50000), (3563/6250), (5637/50000), (391/4000), (1877711103551/1680000000000), ⟨(2402757297/5000000000), (610805163/1250000000)⟩, ⟨(-90565913933499/125000000000000), (-184418830816641/500000000000000)⟩⟩,
   [⟨⟨(38/105), (61/168)⟩, [strip304Cell0, strip304Cell1]⟩]⟩

theorem strip304Box0_checked : strip304Box0.check 15 = true := by decide +kernel

def strip304Box1 : CountCover :=
  ⟨⟨⟨(38/105), (61/168)⟩, ⟨(-38377/50000), (40427/100000)⟩, (357/2500), (90069/100000), (20161/50000), (59881/100000), (357/2500), (12303/100000), (1877711103551/1680000000000), ⟨(2402757297/5000000000), (4906904179/10000000000)⟩, ⟨(-188312261677483/500000000000000), (198371415244433/1000000000000000)⟩⟩,
   [⟨⟨(38/105), (29/80)⟩, [strip304Cell2, strip304Cell3, strip304Cell5, strip304Cell6, strip304Cell7]⟩,
    ⟨⟨(29/80), (61/168)⟩, [strip304Cell2, strip304Cell4, strip304Cell5, strip304Cell6, strip304Cell7]⟩]⟩

theorem strip304Box1_checked : strip304Box1.check 15 = true := by decide +kernel

def strip304Box2 : CountCover :=
  ⟨⟨⟨(38/105), (61/168)⟩, ⟨(20213/50000), (20959/20000)⟩, (8099/100000), (11783/12500), (34721/100000), (53477/100000), (8099/100000), (3547/50000), (1877711103551/1680000000000), ⟨(2402757297/5000000000), (4864734521/10000000000)⟩, ⟨(48566933244261/250000000000000), (101959970825639/200000000000000)⟩⟩,
   [⟨⟨(38/105), (61/168)⟩, [strip304Cell8]⟩]⟩

theorem strip304Box2_checked : strip304Box2.check 15 = true := by decide +kernel

def strip304Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip304Box0, strip304Box0_checked⟩,
   ⟨strip304Box1, strip304Box1_checked⟩,
   ⟨strip304Box2, strip304Box2_checked⟩]

end Sharp.Step15.CountPlacement
