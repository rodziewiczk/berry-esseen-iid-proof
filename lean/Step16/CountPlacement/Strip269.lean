module

public import Step16.Cover.Strip269

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip269Cell0 : CountRectangle :=
  ⟨0, 4, ⟨(269/840), (9/28)⟩, ⟨(1/4), (1/2)⟩, strip269From0.certified 0 (by decide +kernel)⟩

def strip269Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(269/840), (9/28)⟩, ⟨(-1/2), 0⟩, strip269From0.certified 1 (by decide +kernel)⟩

def strip269Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(269/840), (9/28)⟩, ⟨(-1/2), 0⟩, strip269From0.certified 2 (by decide +kernel)⟩

def strip269Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(269/840), (77/240)⟩, ⟨0, (1/16)⟩, strip269From0.certified 3 (by decide +kernel)⟩

def strip269Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(77/240), (9/28)⟩, ⟨0, (1/16)⟩, strip269From0.certified 4 (by decide +kernel)⟩

def strip269Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(269/840), (77/240)⟩, ⟨(1/16), (1/8)⟩, strip269From0.certified 5 (by decide +kernel)⟩

def strip269Cell6 : CountRectangle :=
  ⟨6, 5, ⟨(77/240), (9/28)⟩, ⟨(1/16), (1/8)⟩, strip269From0.certified 6 (by decide +kernel)⟩

def strip269Cell7 : CountRectangle :=
  ⟨7, 5, ⟨(269/840), (77/240)⟩, ⟨(1/8), (3/16)⟩, strip269From0.certified 7 (by decide +kernel)⟩

def strip269Cell8 : CountRectangle :=
  ⟨8, 5, ⟨(77/240), (9/28)⟩, ⟨(1/8), (3/16)⟩, strip269From0.certified 8 (by decide +kernel)⟩

def strip269Cell9 : CountRectangle :=
  ⟨9, 6, ⟨(269/840), (9/28)⟩, ⟨(-13/16), (-3/4)⟩, strip269From0.certified 9 (by decide +kernel)⟩

def strip269Cell10 : CountRectangle :=
  ⟨10, 6, ⟨(269/840), (9/28)⟩, ⟨(-3/4), (-1/2)⟩, strip269From0.certified 10 (by decide +kernel)⟩

def strip269Cell11 : CountRectangle :=
  ⟨11, 5, ⟨(269/840), (9/28)⟩, ⟨0, (1/2)⟩, strip269From0.certified 11 (by decide +kernel)⟩

def strip269Cell12 : CountRectangle :=
  ⟨12, 6, ⟨(269/840), (9/28)⟩, ⟨(-1/2), 0⟩, strip269From0.certified 12 (by decide +kernel)⟩

def strip269Box0 : CountCover :=
  ⟨⟨⟨(269/840), (9/28)⟩, ⟨(-158519/100000), (-3839/5000)⟩, (607/4000), (45433/50000), (42407/100000), (13181/20000), (607/4000), (2233/20000), (338005847899/280000000000), ⟨(116641989/250000000), (298169297/625000000)⟩, ⟨(-47265498791143/62500000000000), (-447788595771/1250000000000)⟩⟩,
   [⟨⟨(269/840), (9/28)⟩, [strip269Cell0, strip269Cell1]⟩]⟩

theorem strip269Box0_checked : strip269Box0.check 16 = true := by decide +kernel

def strip269Box1 : CountCover :=
  ⟨⟨⟨(269/840), (9/28)⟩, ⟨(-76781/100000), (36433/100000)⟩, (18637/100000), (44361/50000), (44931/100000), (17079/25000), (18637/100000), (13717/100000), (1796147838884656774028953331988161425677297313456599849199427/1489117306963037910716982958855334246301926485514940000000000), ⟨(116641989/250000000), (1198333139/2500000000)⟩, ⟨(-92009216745559/250000000000000), (43658871253187/250000000000000)⟩⟩,
   [⟨⟨(269/840), (77/240)⟩, [strip269Cell2, strip269Cell3, strip269Cell5, strip269Cell7, strip269Cell9, strip269Cell10]⟩,
    ⟨⟨(77/240), (9/28)⟩, [strip269Cell2, strip269Cell4, strip269Cell6, strip269Cell8, strip269Cell9, strip269Cell10]⟩]⟩

theorem strip269Box1_checked : strip269Box1.check 16 = true := by decide +kernel

def strip269Box2 : CountCover :=
  ⟨⟨⟨(269/840), (9/28)⟩, ⟨(2277/6250), (30571/25000)⟩, (5833/50000), (18583/20000), (9661/25000), (62197/100000), (5833/50000), (543/6250), (338005847899/280000000000), ⟨(116641989/250000000), (949533559/2000000000)⟩, ⟨(265593808953/1562500000000), (29028190432189/50000000000000)⟩⟩,
   [⟨⟨(269/840), (9/28)⟩, [strip269Cell11, strip269Cell12]⟩]⟩

theorem strip269Box2_checked : strip269Box2.check 16 = true := by decide +kernel

def strip269Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip269Box0, strip269Box0_checked⟩,
   ⟨strip269Box1, strip269Box1_checked⟩,
   ⟨strip269Box2, strip269Box2_checked⟩]

end Sharp.Step16.CountPlacement
