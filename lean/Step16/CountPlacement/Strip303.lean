module

public import Step16.Cover.Strip303

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip303Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(101/280), (38/105)⟩, ⟨(-1/2), 0⟩, strip303From0.certified 0 (by decide +kernel)⟩

def strip303Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(101/280), (38/105)⟩, ⟨0, (1/8)⟩, strip303From0.certified 1 (by decide +kernel)⟩

def strip303Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(101/280), (1213/3360)⟩, ⟨(1/8), (5/32)⟩, strip303From0.certified 2 (by decide +kernel)⟩

def strip303Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(1213/3360), (607/1680)⟩, ⟨(1/8), (5/32)⟩, strip303From0.certified 3 (by decide +kernel)⟩

def strip303Cell4 : CountRectangle :=
  ⟨4, 6, ⟨(101/280), (607/1680)⟩, ⟨(-27/32), (-13/16)⟩, strip303From0.certified 4 (by decide +kernel)⟩

def strip303Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(607/1680), (81/224)⟩, ⟨(1/8), (5/32)⟩, strip303From0.certified 5 (by decide +kernel)⟩

def strip303Cell6 : CountRectangle :=
  ⟨6, 5, ⟨(81/224), (38/105)⟩, ⟨(1/8), (5/32)⟩, strip303From0.certified 6 (by decide +kernel)⟩

def strip303Cell7 : CountRectangle :=
  ⟨7, 6, ⟨(607/1680), (38/105)⟩, ⟨(-27/32), (-13/16)⟩, strip303From0.certified 7 (by decide +kernel)⟩

def strip303Cell8 : CountRectangle :=
  ⟨8, 6, ⟨(101/280), (38/105)⟩, ⟨(-13/16), (-3/4)⟩, strip303From0.certified 8 (by decide +kernel)⟩

def strip303Cell9 : CountRectangle :=
  ⟨9, 6, ⟨(101/280), (38/105)⟩, ⟨(-3/4), (-1/2)⟩, strip303From0.certified 9 (by decide +kernel)⟩

def strip303Cell10 : CountRectangle :=
  ⟨10, 6, ⟨(101/280), (38/105)⟩, ⟨(-1/2), 0⟩, strip303From0.certified 10 (by decide +kernel)⟩

def strip303Cell11 : CountRectangle :=
  ⟨11, 6, ⟨(101/280), (38/105)⟩, ⟨(-1/2), 0⟩, strip303From0.certified 11 (by decide +kernel)⟩

def strip303Cell12 : CountRectangle :=
  ⟨12, 6, ⟨(101/280), (38/105)⟩, ⟨0, (1/2)⟩, strip303From0.certified 12 (by decide +kernel)⟩

def strip303Box0 : CountCover :=
  ⟨⟨⟨(101/280), (38/105)⟩, ⟨(-3341/2000), (37339/100000)⟩, (14987/100000), (90329/100000), (2581/6250), (30257/50000), (14987/100000), (3213/25000), (1175831657327/1050000000000), ⟨(4802077569/10000000000), (4902005511/10000000000)⟩, ⟨(-16377600412251/20000000000000), (183035983775229/1000000000000000)⟩⟩,
   [⟨⟨(101/280), (1213/3360)⟩, [strip303Cell0, strip303Cell1, strip303Cell2, strip303Cell4, strip303Cell8, strip303Cell9, strip303Cell10]⟩,
    ⟨⟨(1213/3360), (607/1680)⟩, [strip303Cell0, strip303Cell1, strip303Cell3, strip303Cell4, strip303Cell8, strip303Cell9, strip303Cell10]⟩,
    ⟨⟨(607/1680), (81/224)⟩, [strip303Cell0, strip303Cell1, strip303Cell5, strip303Cell7, strip303Cell8, strip303Cell9, strip303Cell10]⟩,
    ⟨⟨(81/224), (38/105)⟩, [strip303Cell0, strip303Cell1, strip303Cell6, strip303Cell7, strip303Cell8, strip303Cell9, strip303Cell10]⟩]⟩

theorem strip303Box0_checked : strip303Box0.check 16 = true := by decide +kernel

def strip303Box1 : CountCover :=
  ⟨⟨⟨(101/280), (38/105)⟩, ⟨(18669/50000), (102071/100000)⟩, (963/12500), (47427/50000), (33617/100000), (13097/25000), (963/12500), (1689/25000), (1175831657327/1050000000000), ⟨(4802077569/10000000000), (485535483/1000000000)⟩, ⟨(89649986135661/500000000000000), (49559092285293/100000000000000)⟩⟩,
   [⟨⟨(101/280), (38/105)⟩, [strip303Cell11, strip303Cell12]⟩]⟩

theorem strip303Box1_checked : strip303Box1.check 16 = true := by decide +kernel

def strip303Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip303Box0, strip303Box0_checked⟩,
   ⟨strip303Box1, strip303Box1_checked⟩]

end Sharp.Step16.CountPlacement
