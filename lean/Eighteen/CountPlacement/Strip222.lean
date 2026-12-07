module

public import Eighteen.Cover.Strip222

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip222Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(37/140), (223/840)⟩, ⟨(-5/8), (-1/2)⟩, strip222From0.certified 0 (by decide +kernel)⟩

def strip222Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(37/140), (223/840)⟩, ⟨(-1/2), (-3/8)⟩, strip222From0.certified 1 (by decide +kernel)⟩

def strip222Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(37/140), (89/336)⟩, ⟨(-3/8), (-5/16)⟩, strip222From0.certified 2 (by decide +kernel)⟩

def strip222Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(89/336), (223/840)⟩, ⟨(-3/8), (-5/16)⟩, strip222From0.certified 3 (by decide +kernel)⟩

def strip222Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(37/140), (89/336)⟩, ⟨(-5/16), (-1/4)⟩, strip222From0.certified 4 (by decide +kernel)⟩

def strip222Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(89/336), (223/840)⟩, ⟨(-5/16), (-1/4)⟩, strip222From0.certified 5 (by decide +kernel)⟩

def strip222Cell6 : CountRectangle :=
  ⟨6, 5, ⟨(37/140), (223/840)⟩, ⟨(-1/4), 0⟩, strip222From0.certified 6 (by decide +kernel)⟩

def strip222Box0 : CountCover :=
  ⟨⟨⟨(37/140), (223/840)⟩, ⟨(-15727/20000), (6109/20000)⟩, (816/3125), (8727/10000), (54827/100000), (39773/50000), (816/3125), (7539/50000), (8867439701354572723016219337517239504783590844091/6608984366426385297283963683039454561800000000000), ⟨(2204760619/5000000000), (4577174341/10000000000)⟩, ⟨(-71985220860907/200000000000000), (27961958049169/200000000000000)⟩⟩,
   [⟨⟨(37/140), (89/336)⟩, [strip222Cell0, strip222Cell1, strip222Cell2, strip222Cell4, strip222Cell6]⟩,
    ⟨⟨(89/336), (223/840)⟩, [strip222Cell0, strip222Cell1, strip222Cell3, strip222Cell5, strip222Cell6]⟩]⟩

theorem strip222Box0_checked : strip222Box0.check 18 = true := by decide +kernel

def strip222Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip222Box0, strip222Box0_checked⟩]

end Sharp.Eighteen.CountPlacement
