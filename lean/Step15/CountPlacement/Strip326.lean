module

public import Step15.Cover.Strip326

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip326Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(163/420), (109/280)⟩, ⟨0, (1/2)⟩, strip326From0.certified 0 (by decide +kernel)⟩

def strip326Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(163/420), (109/280)⟩, ⟨0, (1/2)⟩, strip326From0.certified 1 (by decide +kernel)⟩

def strip326Cell2 : CountRectangle :=
  ⟨2, 6, ⟨(163/420), (109/280)⟩, ⟨(-1/2), 0⟩, strip326From0.certified 2 (by decide +kernel)⟩

def strip326Cell3 : CountRectangle :=
  ⟨3, 6, ⟨(163/420), (109/280)⟩, ⟨0, (1/2)⟩, strip326From0.certified 3 (by decide +kernel)⟩

def strip326Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(163/420), (109/280)⟩, ⟨(1/4), (1/2)⟩, strip326From0.certified 4 (by decide +kernel)⟩

def strip326Cell5 : CountRectangle :=
  ⟨5, 6, ⟨(163/420), (109/280)⟩, ⟨(-1/2), 0⟩, strip326From0.certified 5 (by decide +kernel)⟩

def strip326Cell6 : CountRectangle :=
  ⟨6, 6, ⟨(163/420), (109/280)⟩, ⟨0, (1/2)⟩, strip326From0.certified 6 (by decide +kernel)⟩

def strip326Cell7 : CountRectangle :=
  ⟨7, 6, ⟨(163/420), (109/280)⟩, ⟨0, (1/2)⟩, strip326From0.certified 7 (by decide +kernel)⟩

def strip326Box0 : CountCover :=
  ⟨⟨⟨(163/420), (109/280)⟩, ⟨(-64583/50000), (-15209/20000)⟩, (1367/20000), (95001/100000), (34281/100000), (9879/20000), (1367/20000), (6497/100000), (430293597941/400000000000), ⟨(2436582259/5000000000), (4922387771/10000000000)⟩, ⟨(-317902569414493/500000000000000), (-37057979577131/100000000000000)⟩⟩,
   [⟨⟨(163/420), (109/280)⟩, [strip326Cell0]⟩]⟩

theorem strip326Box0_checked : strip326Box0.check 15 = true := by decide +kernel

def strip326Box1 : CountCover :=
  ⟨⟨⟨(163/420), (109/280)⟩, ⟨(-38023/50000), (40899/100000)⟩, (4999/50000), (579/625), (36099/100000), (51963/100000), (4999/50000), (9501/100000), (430293597941/400000000000), ⟨(2436582259/5000000000), (988752103/2000000000)⟩, ⟨(-37595321212369/100000000000000), (40438972260597/200000000000000)⟩⟩,
   [⟨⟨(163/420), (109/280)⟩, [strip326Cell1, strip326Cell2, strip326Cell3]⟩]⟩

theorem strip326Box1_checked : strip326Box1.check 15 = true := by decide +kernel

def strip326Box2 : CountCover :=
  ⟨⟨⟨(163/420), (109/280)⟩, ⟨(-38023/50000), (40899/100000)⟩, (7827/50000), (89277/100000), (47679/100000), (33391/50000), (7827/50000), (1923/12500), (15361/12000), ⟨(2436582259/5000000000), (1245437541/2500000000)⟩, ⟨(-47355271621443/125000000000000), (50937149989359/250000000000000)⟩⟩,
   [⟨⟨(163/420), (109/280)⟩, [strip326Cell4, strip326Cell5, strip326Cell6]⟩]⟩

theorem strip326Box2_checked : strip326Box2.check 15 = true := by decide +kernel

def strip326Box3 : CountCover :=
  ⟨⟨⟨(163/420), (109/280)⟩, ⟨(20449/50000), (46301/50000)⟩, (5791/100000), (4783/5000), (2029/6250), (23861/50000), (5791/100000), (5547/100000), (430293597941/400000000000), ⟨(2436582259/5000000000), (4915312947/10000000000)⟩, ⟨(49825670614291/250000000000000), (227583904759047/500000000000000)⟩⟩,
   [⟨⟨(163/420), (109/280)⟩, [strip326Cell7]⟩]⟩

theorem strip326Box3_checked : strip326Box3.check 15 = true := by decide +kernel

def strip326Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip326Box0, strip326Box0_checked⟩,
   ⟨strip326Box1, strip326Box1_checked⟩,
   ⟨strip326Box2, strip326Box2_checked⟩,
   ⟨strip326Box3, strip326Box3_checked⟩]

end Sharp.Step15.CountPlacement
