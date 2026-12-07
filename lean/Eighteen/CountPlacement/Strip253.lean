module

public import Eighteen.Cover.Strip253

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip253Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(253/840), (127/420)⟩, ⟨(-1/2), 0⟩, strip253From0.certified 0 (by decide +kernel)⟩

def strip253Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(253/840), (169/560)⟩, ⟨0, (1/16)⟩, strip253From0.certified 1 (by decide +kernel)⟩

def strip253Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(169/560), (127/420)⟩, ⟨0, (1/16)⟩, strip253From0.certified 2 (by decide +kernel)⟩

def strip253Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(253/840), (169/560)⟩, ⟨(1/16), (1/8)⟩, strip253From0.certified 3 (by decide +kernel)⟩

def strip253Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(169/560), (127/420)⟩, ⟨(1/16), (1/8)⟩, strip253From0.certified 4 (by decide +kernel)⟩

def strip253Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(253/840), (127/420)⟩, ⟨0, (1/8)⟩, strip253From0.certified 5 (by decide +kernel)⟩

def strip253Cell6 : CountRectangle :=
  ⟨6, 5, ⟨(253/840), (169/560)⟩, ⟨(1/8), (3/16)⟩, strip253From0.certified 6 (by decide +kernel)⟩

def strip253Cell7 : CountRectangle :=
  ⟨7, 5, ⟨(169/560), (127/420)⟩, ⟨(1/8), (3/16)⟩, strip253From0.certified 7 (by decide +kernel)⟩

def strip253Cell8 : CountRectangle :=
  ⟨8, 6, ⟨(253/840), (127/420)⟩, ⟨(-13/16), (-3/4)⟩, strip253From0.certified 8 (by decide +kernel)⟩

def strip253Cell9 : CountRectangle :=
  ⟨9, 5, ⟨(253/840), (127/420)⟩, ⟨(1/4), (1/2)⟩, strip253From0.certified 9 (by decide +kernel)⟩

def strip253Cell10 : CountRectangle :=
  ⟨10, 6, ⟨(253/840), (127/420)⟩, ⟨(-1/2), 0⟩, strip253From0.certified 10 (by decide +kernel)⟩

def strip253Cell11 : CountRectangle :=
  ⟨11, 6, ⟨(253/840), (127/420)⟩, ⟨(-1/2), 0⟩, strip253From0.certified 11 (by decide +kernel)⟩

def strip253Box0 : CountCover :=
  ⟨⟨⟨(253/840), (127/420)⟩, ⟨(-183641/100000), (-4719/6250)⟩, (20181/100000), (89617/100000), (46339/100000), (17759/25000), (20181/100000), (6801/50000), (659829222651753613078720997898734982909315544305145689356107037/528381278652393600036558605611368385865667979642886400000000000), ⟨(4587752971/10000000000), (4713367997/10000000000)⟩, ⟨(-865567612337077/1000000000000000), (-21649606270149/62500000000000)⟩⟩,
   [⟨⟨(253/840), (169/560)⟩, [strip253Cell0, strip253Cell1, strip253Cell3]⟩,
    ⟨⟨(169/560), (127/420)⟩, [strip253Cell0, strip253Cell2, strip253Cell4]⟩]⟩

theorem strip253Box0_checked : strip253Box0.check 18 = true := by decide +kernel

def strip253Box1 : CountCover :=
  ⟨⟨⟨(253/840), (127/420)⟩, ⟨(-15101/20000), (32631/100000)⟩, (15671/100000), (9187/10000), (41167/100000), (32779/50000), (15671/100000), (334/3125), (1004776170887258083708210479930600753223091624934754008541/801549944972554219408637384080722517445926805446875000000), ⟨(4587752971/10000000000), (4686713381/10000000000)⟩, ⟨(-70774058766481/200000000000000), (152932144335411/1000000000000000)⟩⟩,
   [⟨⟨(253/840), (169/560)⟩, [strip253Cell5, strip253Cell6, strip253Cell8, strip253Cell9, strip253Cell10]⟩,
    ⟨⟨(169/560), (127/420)⟩, [strip253Cell5, strip253Cell7, strip253Cell8, strip253Cell9, strip253Cell10]⟩]⟩

theorem strip253Box1_checked : strip253Box1.check 18 = true := by decide +kernel

def strip253Box2 : CountCover :=
  ⟨⟨⟨(253/840), (127/420)⟩, ⟨(3263/10000), (59463/50000)⟩, (9971/100000), (47371/50000), (18161/50000), (1231/2000), (9971/100000), (6959/100000), (32156348574607366165237163281041048888570284648138083/25577694282888830195456329852003729357074600000000000), ⟨(4587752971/10000000000), (4652807287/10000000000)⟩, ⟨(14969837944373/100000000000000), (276669879706881/500000000000000)⟩⟩,
   [⟨⟨(253/840), (127/420)⟩, [strip253Cell11]⟩]⟩

theorem strip253Box2_checked : strip253Box2.check 18 = true := by decide +kernel

def strip253Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip253Box0, strip253Box0_checked⟩,
   ⟨strip253Box1, strip253Box1_checked⟩,
   ⟨strip253Box2, strip253Box2_checked⟩]

end Sharp.Eighteen.CountPlacement
