module

public import Step16.Cover.Strip297

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip297Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(99/280), (149/420)⟩, ⟨(-1/2), 0⟩, strip297From0.certified 0 (by decide +kernel)⟩

def strip297Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(99/280), (149/420)⟩, ⟨0, (1/8)⟩, strip297From0.certified 1 (by decide +kernel)⟩

def strip297Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(99/280), (17/48)⟩, ⟨(1/8), (5/32)⟩, strip297From0.certified 2 (by decide +kernel)⟩

def strip297Cell3 : CountRectangle :=
  ⟨3, 6, ⟨(99/280), (17/48)⟩, ⟨(-27/32), (-13/16)⟩, strip297From0.certified 3 (by decide +kernel)⟩

def strip297Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(17/48), (149/420)⟩, ⟨(1/8), (5/32)⟩, strip297From0.certified 4 (by decide +kernel)⟩

def strip297Cell5 : CountRectangle :=
  ⟨5, 6, ⟨(17/48), (149/420)⟩, ⟨(-27/32), (-13/16)⟩, strip297From0.certified 5 (by decide +kernel)⟩

def strip297Cell6 : CountRectangle :=
  ⟨6, 6, ⟨(99/280), (149/420)⟩, ⟨(-13/16), (-3/4)⟩, strip297From0.certified 6 (by decide +kernel)⟩

def strip297Cell7 : CountRectangle :=
  ⟨7, 6, ⟨(99/280), (149/420)⟩, ⟨(-3/4), (-1/2)⟩, strip297From0.certified 7 (by decide +kernel)⟩

def strip297Cell8 : CountRectangle :=
  ⟨8, 6, ⟨(99/280), (149/420)⟩, ⟨(-3/4), (-1/2)⟩, strip297From0.certified 8 (by decide +kernel)⟩

def strip297Cell9 : CountRectangle :=
  ⟨9, 6, ⟨(99/280), (149/420)⟩, ⟨(-1/2), 0⟩, strip297From0.certified 9 (by decide +kernel)⟩

def strip297Cell10 : CountRectangle :=
  ⟨10, 6, ⟨(99/280), (149/420)⟩, ⟨(-1/2), 0⟩, strip297From0.certified 10 (by decide +kernel)⟩

def strip297Cell11 : CountRectangle :=
  ⟨11, 6, ⟨(99/280), (149/420)⟩, ⟨0, (1/2)⟩, strip297From0.certified 11 (by decide +kernel)⟩

def strip297Box0 : CountCover :=
  ⟨⟨⟨(99/280), (149/420)⟩, ⟨(-85617/50000), (-9503/12500)⟩, (741/5000), (453/500), (8363/20000), (99/160), (741/5000), (12399/100000), (297475283369/262500000000), ⟨(4780781039/10000000000), (97604999/200000000)⟩, ⟨(-8356647199383/10000000000000), (-45431762213617/125000000000000)⟩⟩,
   [⟨⟨(99/280), (17/48)⟩, [strip297Cell0, strip297Cell1, strip297Cell2, strip297Cell3, strip297Cell6, strip297Cell7]⟩,
    ⟨⟨(17/48), (149/420)⟩, [strip297Cell0, strip297Cell1, strip297Cell4, strip297Cell5, strip297Cell6, strip297Cell7]⟩]⟩

theorem strip297Box0_checked : strip297Box0.check 16 = true := by decide +kernel

def strip297Box1 : CountCover :=
  ⟨⟨⟨(99/280), (149/420)⟩, ⟨(-3041/4000), (36937/100000)⟩, (4119/25000), (89453/100000), (1312/3125), (62417/100000), (4119/25000), (13757/100000), (297475283369/262500000000), ⟨(4780781039/10000000000), (244542121/500000000)⟩, ⟨(-743652589961/2000000000000), (9032652323377/50000000000000)⟩⟩,
   [⟨⟨(99/280), (149/420)⟩, [strip297Cell8, strip297Cell9]⟩]⟩

theorem strip297Box1_checked : strip297Box1.check 16 = true := by decide +kernel

def strip297Box2 : CountCover :=
  ⟨⟨⟨(99/280), (149/420)⟩, ⟨(4617/12500), (105287/100000)⟩, (52/625), (9453/10000), (34243/100000), (54037/100000), (52/625), (1777/25000), (297475283369/262500000000), ⟨(4780781039/10000000000), (75600767/156250000)⟩, ⟨(22072866057063/125000000000000), (7959777955129/15625000000000)⟩⟩,
   [⟨⟨(99/280), (149/420)⟩, [strip297Cell10, strip297Cell11]⟩]⟩

theorem strip297Box2_checked : strip297Box2.check 16 = true := by decide +kernel

def strip297Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip297Box0, strip297Box0_checked⟩,
   ⟨strip297Box1, strip297Box1_checked⟩,
   ⟨strip297Box2, strip297Box2_checked⟩]

end Sharp.Step16.CountPlacement
