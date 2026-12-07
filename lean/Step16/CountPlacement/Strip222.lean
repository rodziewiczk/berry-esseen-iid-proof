module

public import Step16.Cover.Strip222

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip222Cell0 : CountRectangle :=
  ⟨0, 4, ⟨(37/140), (223/840)⟩, ⟨(-3/4), (-1/2)⟩, strip222From0.certified 0 (by decide +kernel)⟩

def strip222Cell1 : CountRectangle :=
  ⟨1, 4, ⟨(37/140), (223/840)⟩, ⟨(-1/2), (-3/8)⟩, strip222From0.certified 1 (by decide +kernel)⟩

def strip222Cell2 : CountRectangle :=
  ⟨2, 4, ⟨(37/140), (223/840)⟩, ⟨(-3/8), (-1/4)⟩, strip222From0.certified 2 (by decide +kernel)⟩

def strip222Cell3 : CountRectangle :=
  ⟨3, 4, ⟨(37/140), (223/840)⟩, ⟨(-1/4), 0⟩, strip222From0.certified 3 (by decide +kernel)⟩

def strip222Cell4 : CountRectangle :=
  ⟨4, 4, ⟨(37/140), (223/840)⟩, ⟨(-1/4), 0⟩, strip222From0.certified 4 (by decide +kernel)⟩

def strip222Cell5 : CountRectangle :=
  ⟨5, 4, ⟨(37/140), (223/840)⟩, ⟨0, (1/8)⟩, strip222From0.certified 5 (by decide +kernel)⟩

def strip222Cell6 : CountRectangle :=
  ⟨6, 4, ⟨(37/140), (89/336)⟩, ⟨(1/8), (3/16)⟩, strip222From0.certified 6 (by decide +kernel)⟩

def strip222Cell7 : CountRectangle :=
  ⟨7, 4, ⟨(89/336), (223/840)⟩, ⟨(1/8), (3/16)⟩, strip222From0.certified 7 (by decide +kernel)⟩

def strip222Cell8 : CountRectangle :=
  ⟨8, 5, ⟨(37/140), (89/336)⟩, ⟨(-13/16), (-3/4)⟩, strip222From0.certified 8 (by decide +kernel)⟩

def strip222Cell9 : CountRectangle :=
  ⟨9, 5, ⟨(89/336), (223/840)⟩, ⟨(-13/16), (-3/4)⟩, strip222From0.certified 9 (by decide +kernel)⟩

def strip222Cell10 : CountRectangle :=
  ⟨10, 5, ⟨(37/140), (223/840)⟩, ⟨(-3/4), (-1/2)⟩, strip222From0.certified 10 (by decide +kernel)⟩

def strip222Cell11 : CountRectangle :=
  ⟨11, 5, ⟨(37/140), (223/840)⟩, ⟨(-5/8), (-1/2)⟩, strip222From0.certified 11 (by decide +kernel)⟩

def strip222Cell12 : CountRectangle :=
  ⟨12, 5, ⟨(37/140), (223/840)⟩, ⟨(-1/2), (-1/4)⟩, strip222From0.certified 12 (by decide +kernel)⟩

def strip222Cell13 : CountRectangle :=
  ⟨13, 5, ⟨(37/140), (223/840)⟩, ⟨(-1/4), 0⟩, strip222From0.certified 13 (by decide +kernel)⟩

def strip222Box0 : CountCover :=
  ⟨⟨⟨(37/140), (223/840)⟩, ⟨(-87519/50000), (-40411/50000)⟩, (22907/100000), (43711/50000), (56257/100000), (84041/100000), (22907/100000), (3363/25000), (3951046994446742169856463999837865119743315419821/2941006442231144194645465473417761507128125000000), ⟨(2204760619/5000000000), (4575100631/10000000000)⟩, ⟨(-400408232124489/500000000000000), (-89096581374409/250000000000000)⟩⟩,
   [⟨⟨(37/140), (223/840)⟩, [strip222Cell0, strip222Cell1, strip222Cell2, strip222Cell3]⟩]⟩

theorem strip222Box0_checked : strip222Box0.check 16 = true := by decide +kernel

def strip222Box1 : CountCover :=
  ⟨⟨⟨(37/140), (223/840)⟩, ⟨(-80823/100000), (33739/100000)⟩, (21311/100000), (3533/4000), (25487/50000), (2382/3125), (21311/100000), (6213/50000), (20363218216787535210360188008001730761275720873599907871188347/15108197363245579579294421144276176435219575125120600000000000), ⟨(2204760619/5000000000), (1141046553/2500000000)⟩, ⟨(-92222805553119/250000000000000), (38497769651667/250000000000000)⟩⟩,
   [⟨⟨(37/140), (89/336)⟩, [strip222Cell4, strip222Cell5, strip222Cell6, strip222Cell8, strip222Cell10]⟩,
    ⟨⟨(89/336), (223/840)⟩, [strip222Cell4, strip222Cell5, strip222Cell7, strip222Cell9, strip222Cell10]⟩]⟩

theorem strip222Box1_checked : strip222Box1.check 16 = true := by decide +kernel

def strip222Box2 : CountCover :=
  ⟨⟨⟨(37/140), (223/840)⟩, ⟨(16869/50000), (148299/100000)⟩, (26821/100000), (42461/50000), (58977/100000), (3439/4000), (26821/100000), (4017/25000), (124090019572278419829671394469314524603211776881837/92816723460333635661143717472574820690100000000000), ⟨(2204760619/5000000000), (2300878679/5000000000)⟩, ⟨(37192106881911/250000000000000), (341218007217021/500000000000000)⟩⟩,
   [⟨⟨(37/140), (223/840)⟩, [strip222Cell11, strip222Cell12, strip222Cell13]⟩]⟩

theorem strip222Box2_checked : strip222Box2.check 16 = true := by decide +kernel

def strip222Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip222Box0, strip222Box0_checked⟩,
   ⟨strip222Box1, strip222Box1_checked⟩,
   ⟨strip222Box2, strip222Box2_checked⟩]

end Sharp.Step16.CountPlacement
