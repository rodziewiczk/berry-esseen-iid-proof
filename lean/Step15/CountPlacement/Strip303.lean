module

public import Step15.Cover.Strip303

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip303Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(101/280), (38/105)⟩, ⟨(-1/2), 0⟩, strip303From0.certified 0 (by decide +kernel)⟩

def strip303Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(101/280), (38/105)⟩, ⟨0, (1/2)⟩, strip303From0.certified 1 (by decide +kernel)⟩

def strip303Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(101/280), (38/105)⟩, ⟨0, (1/8)⟩, strip303From0.certified 2 (by decide +kernel)⟩

def strip303Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(101/280), (607/1680)⟩, ⟨(1/8), (5/32)⟩, strip303From0.certified 3 (by decide +kernel)⟩

def strip303Cell4 : CountRectangle :=
  ⟨4, 6, ⟨(101/280), (607/1680)⟩, ⟨(-27/32), (-13/16)⟩, strip303From0.certified 4 (by decide +kernel)⟩

def strip303Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(607/1680), (38/105)⟩, ⟨(1/8), (5/32)⟩, strip303From0.certified 5 (by decide +kernel)⟩

def strip303Cell6 : CountRectangle :=
  ⟨6, 6, ⟨(607/1680), (38/105)⟩, ⟨(-27/32), (-13/16)⟩, strip303From0.certified 6 (by decide +kernel)⟩

def strip303Cell7 : CountRectangle :=
  ⟨7, 6, ⟨(101/280), (38/105)⟩, ⟨(-13/16), (-3/4)⟩, strip303From0.certified 7 (by decide +kernel)⟩

def strip303Cell8 : CountRectangle :=
  ⟨8, 6, ⟨(101/280), (38/105)⟩, ⟨(-3/4), (-1/2)⟩, strip303From0.certified 8 (by decide +kernel)⟩

def strip303Cell9 : CountRectangle :=
  ⟨9, 6, ⟨(101/280), (38/105)⟩, ⟨(-1/2), 0⟩, strip303From0.certified 9 (by decide +kernel)⟩

def strip303Cell10 : CountRectangle :=
  ⟨10, 6, ⟨(101/280), (38/105)⟩, ⟨(-1/2), 0⟩, strip303From0.certified 10 (by decide +kernel)⟩

def strip303Box0 : CountCover :=
  ⟨⟨⟨(101/280), (38/105)⟩, ⟨(-148273/100000), (-76753/100000)⟩, (5771/50000), (22993/25000), (2403/6250), (11491/20000), (5771/50000), (199/2000), (1175831657327/1050000000000), ⟨(4802077569/10000000000), (1221229841/2500000000)⟩, ⟨(-181075412214593/250000000000000), (-368573859653457/1000000000000000)⟩⟩,
   [⟨⟨(101/280), (38/105)⟩, [strip303Cell0, strip303Cell1]⟩]⟩

theorem strip303Box0_checked : strip303Box0.check 15 = true := by decide +kernel

def strip303Box1 : CountCover :=
  ⟨⟨⟨(101/280), (38/105)⟩, ⟨(-38377/50000), (40427/100000)⟩, (14443/100000), (89977/100000), (40459/100000), (60233/100000), (14443/100000), (2477/20000), (1175831657327/1050000000000), ⟨(4802077569/10000000000), (2452337517/5000000000)⟩, ⟨(-94113356889909/250000000000000), (99140648799759/500000000000000)⟩⟩,
   [⟨⟨(101/280), (607/1680)⟩, [strip303Cell2, strip303Cell3, strip303Cell4, strip303Cell7, strip303Cell8, strip303Cell9]⟩,
    ⟨⟨(607/1680), (38/105)⟩, [strip303Cell2, strip303Cell5, strip303Cell6, strip303Cell7, strip303Cell8, strip303Cell9]⟩]⟩

theorem strip303Box1_checked : strip303Box1.check 15 = true := by decide +kernel

def strip303Box2 : CountCover :=
  ⟨⟨⟨(101/280), (38/105)⟩, ⟨(20213/50000), (6587/6250)⟩, (1027/12500), (94197/100000), (34891/100000), (53793/100000), (1027/12500), (3583/50000), (1175831657327/1050000000000), ⟨(4802077569/10000000000), (2431085347/5000000000)⟩, ⟨(97064393902197/500000000000000), (16013559180689/31250000000000)⟩⟩,
   [⟨⟨(101/280), (38/105)⟩, [strip303Cell10]⟩]⟩

theorem strip303Box2_checked : strip303Box2.check 15 = true := by decide +kernel

def strip303Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip303Box0, strip303Box0_checked⟩,
   ⟨strip303Box1, strip303Box1_checked⟩,
   ⟨strip303Box2, strip303Box2_checked⟩]

end Sharp.Step15.CountPlacement
