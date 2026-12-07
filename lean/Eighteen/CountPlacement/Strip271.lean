module

public import Eighteen.Cover.Strip271

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip271Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(271/840), (97042293727901/300000000000000)⟩, ⟨(-1/2), 0⟩, strip271From0.certified 0 (by decide +kernel)⟩

def strip271Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(271/840), (34/105)⟩, ⟨0, (1/8)⟩, strip271From0.certified 1 (by decide +kernel)⟩

def strip271Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(271/840), (181/560)⟩, ⟨(1/8), (3/16)⟩, strip271From0.certified 2 (by decide +kernel)⟩

def strip271Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(181/560), (34/105)⟩, ⟨(1/8), (3/16)⟩, strip271From0.certified 3 (by decide +kernel)⟩

def strip271Cell4 : CountRectangle :=
  ⟨4, 6, ⟨(271/840), (34/105)⟩, ⟨(-13/16), (-3/4)⟩, strip271From0.certified 4 (by decide +kernel)⟩

def strip271Cell5 : CountRectangle :=
  ⟨5, 6, ⟨(271/840), (34/105)⟩, ⟨(-3/4), (-1/2)⟩, strip271From0.certified 5 (by decide +kernel)⟩

def strip271Cell6 : CountRectangle :=
  ⟨6, 6, ⟨(271/840), (34/105)⟩, ⟨(-1/2), 0⟩, strip271From0.certified 6 (by decide +kernel)⟩

def strip271Cell7 : CountRectangle :=
  ⟨7, 6, ⟨(271/840), (34/105)⟩, ⟨0, (1/4)⟩, strip271From0.certified 7 (by decide +kernel)⟩

def strip271Cell8 : CountRectangle :=
  ⟨8, 6, ⟨(271/840), (34/105)⟩, ⟨(1/4), (1/2)⟩, strip271From0.certified 8 (by decide +kernel)⟩

def strip271Box0 : CountCover :=
  ⟨⟨⟨(271/840), (34/105)⟩, ⟨(-8617/5000), (8079/6250)⟩, (497/3125), (18287/20000), (40981/100000), (31923/50000), (497/3125), (1183/10000), (630641966177/525000000000), ⟨(4674783393/10000000000), (4772760959/10000000000)⟩, ⟨(-41126881183703/50000000000000), (38559135787761/62500000000000)⟩⟩,
   [⟨⟨(271/840), (181/560)⟩, [strip271Cell0, strip271Cell1, strip271Cell2, strip271Cell4, strip271Cell5, strip271Cell6, strip271Cell7, strip271Cell8]⟩,
    ⟨⟨(181/560), (97042293727901/300000000000000)⟩, [strip271Cell0, strip271Cell1, strip271Cell3, strip271Cell4, strip271Cell5, strip271Cell6, strip271Cell7, strip271Cell8]⟩,
    ⟨⟨(97042293727901/300000000000000), (34/105)⟩, [strip271Cell1, strip271Cell3, strip271Cell4, strip271Cell5, strip271Cell6, strip271Cell7, strip271Cell8]⟩]⟩

theorem strip271Box0_checked : strip271Box0.check 18 = true := by decide +kernel

def strip271Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip271Box0, strip271Box0_checked⟩]

end Sharp.Eighteen.CountPlacement
