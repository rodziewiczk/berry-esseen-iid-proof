module

public import Eighteen.Cover.Strip246

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip246Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(41/140), (247/840)⟩, ⟨(-3/4), (-1/2)⟩, strip246From0.certified 0 (by decide +kernel)⟩

def strip246Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(41/140), (247/840)⟩, ⟨(-1/2), (-3/8)⟩, strip246From0.certified 1 (by decide +kernel)⟩

def strip246Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(41/140), (247/840)⟩, ⟨(-3/8), (-1/4)⟩, strip246From0.certified 2 (by decide +kernel)⟩

def strip246Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(41/140), (247/840)⟩, ⟨(-1/4), 0⟩, strip246From0.certified 3 (by decide +kernel)⟩

def strip246Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(41/140), (247/840)⟩, ⟨(-1/2), 0⟩, strip246From0.certified 4 (by decide +kernel)⟩

def strip246Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(41/140), (247/840)⟩, ⟨0, (1/8)⟩, strip246From0.certified 5 (by decide +kernel)⟩

def strip246Cell6 : CountRectangle :=
  ⟨6, 5, ⟨(41/140), (493/1680)⟩, ⟨(1/8), (3/16)⟩, strip246From0.certified 6 (by decide +kernel)⟩

def strip246Cell7 : CountRectangle :=
  ⟨7, 5, ⟨(493/1680), (247/840)⟩, ⟨(1/8), (3/16)⟩, strip246From0.certified 7 (by decide +kernel)⟩

def strip246Cell8 : CountRectangle :=
  ⟨8, 5, ⟨(41/140), (247/840)⟩, ⟨(3/16), (1/4)⟩, strip246From0.certified 8 (by decide +kernel)⟩

def strip246Cell9 : CountRectangle :=
  ⟨9, 5, ⟨(41/140), (247/840)⟩, ⟨(1/4), (1/2)⟩, strip246From0.certified 9 (by decide +kernel)⟩

def strip246Cell10 : CountRectangle :=
  ⟨10, 5, ⟨(41/140), (247/840)⟩, ⟨0, (1/2)⟩, strip246From0.certified 10 (by decide +kernel)⟩

def strip246Cell11 : CountRectangle :=
  ⟨11, 6, ⟨(41/140), (247/840)⟩, ⟨(-1/2), 0⟩, strip246From0.certified 11 (by decide +kernel)⟩

def strip246Box0 : CountCover :=
  ⟨⟨⟨(41/140), (247/840)⟩, ⟨(-183953/100000), (-37869/50000)⟩, (22057/100000), (17761/20000), (48457/100000), (4611/6250), (22057/100000), (7151/50000), (7753463396086462322460153777013419155328294361284468017527087/6116600460056319108093624609245418762978915887929995000000000), ⟨(455073441/1000000000), (937736649/2000000000)⟩, ⟨(-172499469793497/200000000000000), (-17233176137229/50000000000000)⟩⟩,
   [⟨⟨(41/140), (247/840)⟩, [strip246Cell0, strip246Cell1, strip246Cell2, strip246Cell3]⟩]⟩

theorem strip246Box0_checked : strip246Box0.check 18 = true := by decide +kernel

def strip246Box1 : CountCover :=
  ⟨⟨⟨(41/140), (247/840)⟩, ⟨(-75739/100000), (8119/25000)⟩, (16339/100000), (91677/100000), (42463/100000), (67173/100000), (16339/100000), (5369/50000), (66771421747272352651345843211380471362104108342326975660650977/52375042331578088420524782512747374965357352872881520000000000), ⟨(455073441/1000000000), (2327342041/5000000000)⟩, ⟨(-176270558843299/500000000000000), (18895690030879/125000000000000)⟩⟩,
   [⟨⟨(41/140), (493/1680)⟩, [strip246Cell4, strip246Cell5, strip246Cell6, strip246Cell8, strip246Cell9]⟩,
    ⟨⟨(493/1680), (247/840)⟩, [strip246Cell4, strip246Cell5, strip246Cell7, strip246Cell8, strip246Cell9]⟩]⟩

theorem strip246Box1_checked : strip246Box1.check 18 = true := by decide +kernel

def strip246Box2 : CountCover :=
  ⟨⟨⟨(41/140), (247/840)⟩, ⟨(1299/4000), (126107/100000)⟩, (5607/50000), (18857/20000), (38701/100000), (4011/6250), (5607/50000), (7469/100000), (86445932741227621888205610418599636061917470865653/67597374139776676524169149480190570586880000000000), ⟨(455073441/1000000000), (1155999613/2500000000)⟩, ⟨(591140399859/4000000000000), (145779643196591/250000000000000)⟩⟩,
   [⟨⟨(41/140), (247/840)⟩, [strip246Cell10, strip246Cell11]⟩]⟩

theorem strip246Box2_checked : strip246Box2.check 18 = true := by decide +kernel

def strip246Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip246Box0, strip246Box0_checked⟩,
   ⟨strip246Box1, strip246Box1_checked⟩,
   ⟨strip246Box2, strip246Box2_checked⟩]

end Sharp.Eighteen.CountPlacement
