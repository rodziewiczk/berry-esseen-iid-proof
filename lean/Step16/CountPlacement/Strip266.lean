module

public import Step16.Cover.Strip266

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip266Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(19/60), (89/280)⟩, ⟨(-3/4), (-1/2)⟩, strip266From0.certified 0 (by decide +kernel)⟩

def strip266Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(19/60), (89/280)⟩, ⟨(-1/2), 0⟩, strip266From0.certified 1 (by decide +kernel)⟩

def strip266Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(19/60), (89/280)⟩, ⟨(-1/2), (-1/4)⟩, strip266From0.certified 2 (by decide +kernel)⟩

def strip266Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(19/60), (89/280)⟩, ⟨(-1/4), 0⟩, strip266From0.certified 3 (by decide +kernel)⟩

def strip266Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(19/60), (89/280)⟩, ⟨0, (1/16)⟩, strip266From0.certified 4 (by decide +kernel)⟩

def strip266Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(19/60), (533/1680)⟩, ⟨(1/16), (1/8)⟩, strip266From0.certified 5 (by decide +kernel)⟩

def strip266Cell6 : CountRectangle :=
  ⟨6, 5, ⟨(533/1680), (89/280)⟩, ⟨(1/16), (1/8)⟩, strip266From0.certified 6 (by decide +kernel)⟩

def strip266Cell7 : CountRectangle :=
  ⟨7, 5, ⟨(19/60), (533/1680)⟩, ⟨(1/8), (3/16)⟩, strip266From0.certified 7 (by decide +kernel)⟩

def strip266Cell8 : CountRectangle :=
  ⟨8, 5, ⟨(533/1680), (89/280)⟩, ⟨(1/8), (3/16)⟩, strip266From0.certified 8 (by decide +kernel)⟩

def strip266Cell9 : CountRectangle :=
  ⟨9, 6, ⟨(19/60), (89/280)⟩, ⟨(-13/16), (-3/4)⟩, strip266From0.certified 9 (by decide +kernel)⟩

def strip266Cell10 : CountRectangle :=
  ⟨10, 6, ⟨(2537838358143261/8000000000000000), (89/280)⟩, ⟨(-3/4), (-1/2)⟩, strip266From0.certified 10 (by decide +kernel)⟩

def strip266Cell11 : CountRectangle :=
  ⟨11, 5, ⟨(19/60), (89/280)⟩, ⟨0, (1/2)⟩, strip266From0.certified 11 (by decide +kernel)⟩

def strip266Cell12 : CountRectangle :=
  ⟨12, 6, ⟨(19/60), (89/280)⟩, ⟨(-1/2), 0⟩, strip266From0.certified 12 (by decide +kernel)⟩

def strip266Box0 : CountCover :=
  ⟨⟨⟨(19/60), (89/280)⟩, ⟨(-160143/100000), (-3839/5000)⟩, (8181/50000), (45113/50000), (21877/50000), (13541/20000), (8181/50000), (11839/100000), (145425571575173729100693208147038252675046050999872416803043219/119711705565831762986493762180936703298463550790655200000000000), ⟨(581470239/1250000000), (11912447/25000000)⟩, ⟨(-1907694999921/2500000000000), (-2232264247521/6250000000000)⟩⟩,
   [⟨⟨(19/60), (89/280)⟩, [strip266Cell0, strip266Cell1]⟩]⟩

theorem strip266Box0_checked : strip266Box0.check 16 = true := by decide +kernel

def strip266Box1 : CountCover :=
  ⟨⟨⟨(19/60), (89/280)⟩, ⟨(-76781/100000), (36433/100000)⟩, (3877/20000), (22083/25000), (2867/6250), (69569/100000), (3877/20000), (14127/100000), (1625872393493743264993624432811218942704024314641904057/1339482487757808664932479011431050854714969362500000000), ⟨(581470239/1250000000), (2392381683/5000000000)⟩, ⟨(-183689458002423/500000000000000), (87161641856739/500000000000000)⟩⟩,
   [⟨⟨(19/60), (2537838358143261/8000000000000000)⟩, [strip266Cell2, strip266Cell3, strip266Cell4, strip266Cell5, strip266Cell7, strip266Cell9]⟩,
    ⟨⟨(2537838358143261/8000000000000000), (533/1680)⟩, [strip266Cell2, strip266Cell3, strip266Cell4, strip266Cell5, strip266Cell7, strip266Cell9, strip266Cell10]⟩,
    ⟨⟨(533/1680), (89/280)⟩, [strip266Cell2, strip266Cell3, strip266Cell4, strip266Cell6, strip266Cell8, strip266Cell9, strip266Cell10]⟩]⟩

theorem strip266Box1_checked : strip266Box1.check 16 = true := by decide +kernel

def strip266Box2 : CountCover :=
  ⟨⟨⟨(19/60), (89/280)⟩, ⟨(2277/6250), (62319/50000)⟩, (12151/100000), (18537/20000), (39331/100000), (31591/50000), (12151/100000), (1113/12500), (1702789054383/1400000000000), ⟨(581470239/1250000000), (2368640721/5000000000)⟩, ⟨(1324007734203/7812500000000), (147611321091999/250000000000000)⟩⟩,
   [⟨⟨(19/60), (89/280)⟩, [strip266Cell11, strip266Cell12]⟩]⟩

theorem strip266Box2_checked : strip266Box2.check 16 = true := by decide +kernel

def strip266Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip266Box0, strip266Box0_checked⟩,
   ⟨strip266Box1, strip266Box1_checked⟩,
   ⟨strip266Box2, strip266Box2_checked⟩]

end Sharp.Step16.CountPlacement
