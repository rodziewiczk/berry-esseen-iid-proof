module

public import Step15.Cover.Strip318

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip318Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(53/140), (319/840)⟩, ⟨0, (1/2)⟩, strip318From0.certified 0 (by decide +kernel)⟩

def strip318Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(53/140), (319/840)⟩, ⟨(1/4), (1/2)⟩, strip318From0.certified 1 (by decide +kernel)⟩

def strip318Cell2 : CountRectangle :=
  ⟨2, 6, ⟨(53/140), (319/840)⟩, ⟨(-1/2), 0⟩, strip318From0.certified 2 (by decide +kernel)⟩

def strip318Cell3 : CountRectangle :=
  ⟨3, 6, ⟨(53/140), (319/840)⟩, ⟨(-1/2), 0⟩, strip318From0.certified 3 (by decide +kernel)⟩

def strip318Cell4 : CountRectangle :=
  ⟨4, 6, ⟨(53/140), (319/840)⟩, ⟨0, (1/2)⟩, strip318From0.certified 4 (by decide +kernel)⟩

def strip318Box0 : CountCover :=
  ⟨⟨⟨(53/140), (319/840)⟩, ⟨(-131957/100000), (-38197/50000)⟩, (7309/100000), (5917/6250), (17101/50000), (12601/25000), (7309/100000), (6747/100000), (610293156747/560000000000), ⟨(60628879/125000000), (1225804499/2500000000)⟩, ⟨(-161753484274543/250000000000000), (-2315841291163/6250000000000)⟩⟩,
   [⟨⟨(53/140), (319/840)⟩, [strip318Cell0]⟩]⟩

theorem strip318Box0_checked : strip318Box0.check 15 = true := by decide +kernel

def strip318Box1 : CountCover :=
  ⟨⟨⟨(53/140), (319/840)⟩, ⟨(-15279/20000), (20333/50000)⟩, (5787/50000), (2864/3125), (7513/20000), (10963/20000), (5787/50000), (2661/25000), (610293156747/560000000000), ⟨(60628879/125000000), (986425467/2000000000)⟩, ⟨(-15071594710293/40000000000000), (20056989020511/100000000000000)⟩⟩,
   [⟨⟨(53/140), (319/840)⟩, [strip318Cell1, strip318Cell2]⟩]⟩

theorem strip318Box1_checked : strip318Box1.check 15 = true := by decide +kernel

def strip318Box2 : CountCover :=
  ⟨⟨⟨(53/140), (319/840)⟩, ⟨(8133/20000), (3026/3125)⟩, (263/4000), (9517/10000), (33157/100000), (49667/100000), (263/4000), (1221/20000), (610293156747/560000000000), ⟨(60628879/125000000), (2449112767/5000000000)⟩, ⟨(493094672907/2500000000000), (3705507616471/7812500000000)⟩⟩,
   [⟨⟨(53/140), (319/840)⟩, [strip318Cell3, strip318Cell4]⟩]⟩

theorem strip318Box2_checked : strip318Box2.check 15 = true := by decide +kernel

def strip318Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip318Box0, strip318Box0_checked⟩,
   ⟨strip318Box1, strip318Box1_checked⟩,
   ⟨strip318Box2, strip318Box2_checked⟩]

end Sharp.Step15.CountPlacement
