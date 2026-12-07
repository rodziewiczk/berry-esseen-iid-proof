module

public import Seventeen.Cover.Strip259

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip259Cell0 : CountRectangle :=
  ⟨0, 4, ⟨(37/120), (328380559014217/1062500000000000)⟩, ⟨(1/4), (1/2)⟩, strip259From0.certified 0 (by decide +kernel)⟩

def strip259Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(37/120), (13/42)⟩, ⟨(-1/2), 0⟩, strip259From0.certified 1 (by decide +kernel)⟩

def strip259Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(37/120), (13/42)⟩, ⟨(-1/2), 0⟩, strip259From0.certified 2 (by decide +kernel)⟩

def strip259Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(37/120), (13/42)⟩, ⟨0, (1/16)⟩, strip259From0.certified 3 (by decide +kernel)⟩

def strip259Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(37/120), (173/560)⟩, ⟨(1/16), (1/8)⟩, strip259From0.certified 4 (by decide +kernel)⟩

def strip259Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(173/560), (13/42)⟩, ⟨(1/16), (1/8)⟩, strip259From0.certified 5 (by decide +kernel)⟩

def strip259Cell6 : CountRectangle :=
  ⟨6, 5, ⟨(37/120), (173/560)⟩, ⟨(1/8), (3/16)⟩, strip259From0.certified 6 (by decide +kernel)⟩

def strip259Cell7 : CountRectangle :=
  ⟨7, 5, ⟨(173/560), (13/42)⟩, ⟨(1/8), (3/16)⟩, strip259From0.certified 7 (by decide +kernel)⟩

def strip259Cell8 : CountRectangle :=
  ⟨8, 6, ⟨(37/120), (13/42)⟩, ⟨(-13/16), (-3/4)⟩, strip259From0.certified 8 (by decide +kernel)⟩

def strip259Cell9 : CountRectangle :=
  ⟨9, 6, ⟨(37/120), (13/42)⟩, ⟨(-3/4), (-1/2)⟩, strip259From0.certified 9 (by decide +kernel)⟩

def strip259Cell10 : CountRectangle :=
  ⟨10, 5, ⟨(37/120), (13/42)⟩, ⟨0, (1/2)⟩, strip259From0.certified 10 (by decide +kernel)⟩

def strip259Cell11 : CountRectangle :=
  ⟨11, 6, ⟨(37/120), (13/42)⟩, ⟨(-1/2), 0⟩, strip259From0.certified 11 (by decide +kernel)⟩

def strip259Box0 : CountCover :=
  ⟨⟨⟨(37/120), (13/42)⟩, ⟨(-19999/12500), (-9459/12500)⟩, (2867/20000), (92043/100000), (10319/25000), (16399/25000), (2867/20000), (10097/100000), (1407462713554656685387705911689007253147255688288659/1138579475361737712506328392501048728138155000000000), ⟨(2309025167/5000000000), (2356645783/5000000000)⟩, ⟨(-47130559014217/62500000000000), (-21841069054653/62500000000000)⟩⟩,
   [⟨⟨(37/120), (328380559014217/1062500000000000)⟩, [strip259Cell0, strip259Cell1]⟩,
    ⟨⟨(328380559014217/1062500000000000), (13/42)⟩, [strip259Cell1]⟩]⟩

theorem strip259Box0_checked : strip259Box0.check 17 = true := by decide +kernel

def strip259Box1 : CountCover :=
  ⟨⟨⟨(37/120), (13/42)⟩, ⟨(-75673/100000), (443/1250)⟩, (439/2500), (90243/100000), (43389/100000), (67369/100000), (439/2500), (384/3125), (5280824230912285714768652061809066780785446898237861272897/4279540471858484842849249949803022198430194799346250000000), ⟨(2309025167/5000000000), (94667467/200000000)⟩, ⟨(-7163771230291/20000000000000), (41937687881/250000000000)⟩⟩,
   [⟨⟨(37/120), (173/560)⟩, [strip259Cell2, strip259Cell3, strip259Cell4, strip259Cell6, strip259Cell8, strip259Cell9]⟩,
    ⟨⟨(173/560), (13/42)⟩, [strip259Cell2, strip259Cell3, strip259Cell5, strip259Cell7, strip259Cell8, strip259Cell9]⟩]⟩

theorem strip259Box1_checked : strip259Box1.check 17 = true := by decide +kernel

def strip259Box2 : CountCover :=
  ⟨⟨⟨(37/120), (13/42)⟩, ⟨(35439/100000), (120671/100000)⟩, (10773/100000), (46969/50000), (18741/50000), (62029/100000), (10773/100000), (7697/100000), (1826883347112626556812228560848152854663834414067627/1475511272898904503247685588295522388301040000000000), ⟨(2309025167/5000000000), (2345505701/5000000000)⟩, ⟨(81829542893313/500000000000000), (283034518445371/500000000000000)⟩⟩,
   [⟨⟨(37/120), (13/42)⟩, [strip259Cell10, strip259Cell11]⟩]⟩

theorem strip259Box2_checked : strip259Box2.check 17 = true := by decide +kernel

def strip259Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip259Box0, strip259Box0_checked⟩,
   ⟨strip259Box1, strip259Box1_checked⟩,
   ⟨strip259Box2, strip259Box2_checked⟩]

end Sharp.Seventeen.CountPlacement
