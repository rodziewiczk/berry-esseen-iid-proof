module

public import Seventeen.Cover.Strip228

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip228Cell0 : CountRectangle :=
  ⟨0, 4, ⟨(19/70), (229/840)⟩, ⟨(-1/2), 0⟩, strip228From0.certified 0 (by decide +kernel)⟩

def strip228Cell1 : CountRectangle :=
  ⟨1, 4, ⟨(19/70), (229/840)⟩, ⟨0, (1/8)⟩, strip228From0.certified 1 (by decide +kernel)⟩

def strip228Cell2 : CountRectangle :=
  ⟨2, 4, ⟨(19/70), (229/840)⟩, ⟨(1/8), (3/16)⟩, strip228From0.certified 2 (by decide +kernel)⟩

def strip228Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(19/70), (457/1680)⟩, ⟨(-13/16), (-3/4)⟩, strip228From0.certified 3 (by decide +kernel)⟩

def strip228Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(457/1680), (229/840)⟩, ⟨(-13/16), (-3/4)⟩, strip228From0.certified 4 (by decide +kernel)⟩

def strip228Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(19/70), (229/840)⟩, ⟨(-3/4), (-1/2)⟩, strip228From0.certified 5 (by decide +kernel)⟩

def strip228Cell6 : CountRectangle :=
  ⟨6, 5, ⟨(19/70), (457/1680)⟩, ⟨(-3/4), (-11/16)⟩, strip228From0.certified 6 (by decide +kernel)⟩

def strip228Cell7 : CountRectangle :=
  ⟨7, 5, ⟨(457/1680), (229/840)⟩, ⟨(-3/4), (-11/16)⟩, strip228From0.certified 7 (by decide +kernel)⟩

def strip228Cell8 : CountRectangle :=
  ⟨8, 5, ⟨(19/70), (229/840)⟩, ⟨(-11/16), (-5/8)⟩, strip228From0.certified 8 (by decide +kernel)⟩

def strip228Cell9 : CountRectangle :=
  ⟨9, 5, ⟨(19/70), (229/840)⟩, ⟨(-5/8), (-1/2)⟩, strip228From0.certified 9 (by decide +kernel)⟩

def strip228Cell10 : CountRectangle :=
  ⟨10, 5, ⟨(19/70), (229/840)⟩, ⟨(-1/2), (-1/4)⟩, strip228From0.certified 10 (by decide +kernel)⟩

def strip228Cell11 : CountRectangle :=
  ⟨11, 5, ⟨(19/70), (229/840)⟩, ⟨(-1/4), 0⟩, strip228From0.certified 11 (by decide +kernel)⟩

def strip228Cell12 : CountRectangle :=
  ⟨12, 5, ⟨(19/70), (229/840)⟩, ⟨(-1/2), 0⟩, strip228From0.certified 12 (by decide +kernel)⟩

def strip228Cell13 : CountRectangle :=
  ⟨13, 5, ⟨(19/70), (229/840)⟩, ⟨0, (1/2)⟩, strip228From0.certified 13 (by decide +kernel)⟩

def strip228Box0 : CountCover :=
  ⟨⟨⟨(19/70), (229/840)⟩, ⟨(-42633/25000), (-38947/50000)⟩, (1881/10000), (22583/25000), (12291/25000), (37977/50000), (1881/10000), (5609/50000), (263706377630337644013733787063032038562013385178293600586867/198069567753601081969778030975516680596452436720000000000000), ⟨(1111741601/2500000000), (2287807949/5000000000)⟩, ⟨(-97536116289717/125000000000000), (-43299000134147/125000000000000)⟩⟩,
   [⟨⟨(19/70), (457/1680)⟩, [strip228Cell0, strip228Cell1, strip228Cell2, strip228Cell3, strip228Cell5]⟩,
    ⟨⟨(457/1680), (229/840)⟩, [strip228Cell0, strip228Cell1, strip228Cell2, strip228Cell4, strip228Cell5]⟩]⟩

theorem strip228Box0_checked : strip228Box0.check 17 = true := by decide +kernel

def strip228Box1 : CountCover :=
  ⟨⟨⟨(19/70), (229/840)⟩, ⟨(-15579/20000), (33959/100000)⟩, (4549/20000), (22031/25000), (2091/4000), (77513/100000), (4549/20000), (1721/12500), (1205629240918277172963685647786140171479359876733562807068937/908991464893970584609062772275889857970304380024800000000000), ⟨(1111741601/2500000000), (575105037/1250000000)⟩, ⟨(-8959561371423/25000000000000), (19529991951483/125000000000000)⟩⟩,
   [⟨⟨(19/70), (457/1680)⟩, [strip228Cell6, strip228Cell8, strip228Cell9, strip228Cell10, strip228Cell11]⟩,
    ⟨⟨(457/1680), (229/840)⟩, [strip228Cell7, strip228Cell8, strip228Cell9, strip228Cell10, strip228Cell11]⟩]⟩

theorem strip228Box1_checked : strip228Box1.check 17 = true := by decide +kernel

def strip228Box2 : CountCover :=
  ⟨⟨⟨(19/70), (229/840)⟩, ⟨(16979/50000), (36453/25000)⟩, (17033/100000), (45637/50000), (9447/20000), (73663/100000), (17033/100000), (5051/50000), (59806176600466259906737898861934307604723269308027/44837811585491817673892826381677402360000000000000), ⟨(1111741601/2500000000), (4564179163/10000000000)⟩, ⟨(18876260643379/125000000000000), (166378023028839/250000000000000)⟩⟩,
   [⟨⟨(19/70), (229/840)⟩, [strip228Cell12, strip228Cell13]⟩]⟩

theorem strip228Box2_checked : strip228Box2.check 17 = true := by decide +kernel

def strip228Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip228Box0, strip228Box0_checked⟩,
   ⟨strip228Box1, strip228Box1_checked⟩,
   ⟨strip228Box2, strip228Box2_checked⟩]

end Sharp.Seventeen.CountPlacement
