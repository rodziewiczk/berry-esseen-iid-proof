module

public import Step15.Cover.Strip358

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip358Cell0 : CountRectangle :=
  ⟨0, 6, ⟨(179/420), (359/840)⟩, ⟨(-1/2), 0⟩, strip358From0.certified 0 (by decide +kernel)⟩

def strip358Cell1 : CountRectangle :=
  ⟨1, 6, ⟨(179/420), (359/840)⟩, ⟨0, (1/2)⟩, strip358From0.certified 1 (by decide +kernel)⟩

def strip358Cell2 : CountRectangle :=
  ⟨2, 7, ⟨(179/420), (359/840)⟩, ⟨(-1/2), 0⟩, strip358From0.certified 2 (by decide +kernel)⟩

def strip358Cell3 : CountRectangle :=
  ⟨3, 7, ⟨(179/420), (359/840)⟩, ⟨(-1/2), 0⟩, strip358From0.certified 3 (by decide +kernel)⟩

def strip358Box0 : CountCover :=
  ⟨⟨⟨(179/420), (359/840)⟩, ⟨(-105627/100000), (10427/25000)⟩, (569/10000), (23933/25000), (32777/100000), (42537/100000), (337/6250), (569/10000), (288970379217/280000000000), ⟨(4945221473/10000000000), (2492588049/5000000000)⟩, ⟨(-263284597851723/500000000000000), (25990215586923/125000000000000)⟩⟩,
   [⟨⟨(179/420), (359/840)⟩, [strip358Cell0, strip358Cell1, strip358Cell2]⟩]⟩

theorem strip358Box0_checked : strip358Box0.check 15 = true := by decide +kernel

def strip358Box1 : CountCover :=
  ⟨⟨⟨(179/420), (359/840)⟩, ⟨(41707/100000), (19127/25000)⟩, (3189/100000), (97559/100000), (1527/5000), (3971/10000), (303/10000), (3189/100000), (288970379217/280000000000), ⟨(4945221473/10000000000), (2484212521/5000000000)⟩, ⟨(206250351974411/1000000000000000), (47515532889167/125000000000000)⟩⟩,
   [⟨⟨(179/420), (359/840)⟩, [strip358Cell3]⟩]⟩

theorem strip358Box1_checked : strip358Box1.check 15 = true := by decide +kernel

def strip358Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip358Box0, strip358Box0_checked⟩,
   ⟨strip358Box1, strip358Box1_checked⟩]

end Sharp.Step15.CountPlacement
