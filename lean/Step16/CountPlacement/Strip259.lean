module

public import Step16.Cover.Strip259

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip259Cell0 : CountRectangle :=
  ⟨0, 4, ⟨(37/120), (13/42)⟩, ⟨(1/8), (3/16)⟩, strip259From0.certified 0 (by decide +kernel)⟩

def strip259Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(37/120), (13/42)⟩, ⟨(-13/16), (-3/4)⟩, strip259From0.certified 1 (by decide +kernel)⟩

def strip259Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(37/120), (13/42)⟩, ⟨(-3/4), (-1/2)⟩, strip259From0.certified 2 (by decide +kernel)⟩

def strip259Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(37/120), (13/42)⟩, ⟨(-1/2), 0⟩, strip259From0.certified 3 (by decide +kernel)⟩

def strip259Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(37/120), (13/42)⟩, ⟨(-1/2), (-1/4)⟩, strip259From0.certified 4 (by decide +kernel)⟩

def strip259Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(37/120), (13/42)⟩, ⟨(-1/4), 0⟩, strip259From0.certified 5 (by decide +kernel)⟩

def strip259Cell6 : CountRectangle :=
  ⟨6, 5, ⟨(37/120), (13/42)⟩, ⟨0, (1/8)⟩, strip259From0.certified 6 (by decide +kernel)⟩

def strip259Cell7 : CountRectangle :=
  ⟨7, 5, ⟨(4951596497938809/16000000000000000), (13/42)⟩, ⟨(1/8), (1/4)⟩, strip259From0.certified 7 (by decide +kernel)⟩

def strip259Cell8 : CountRectangle :=
  ⟨8, 5, ⟨(37/120), (13/42)⟩, ⟨0, (1/4)⟩, strip259From0.certified 8 (by decide +kernel)⟩

def strip259Cell9 : CountRectangle :=
  ⟨9, 5, ⟨(37/120), (13/42)⟩, ⟨(1/4), (1/2)⟩, strip259From0.certified 9 (by decide +kernel)⟩

def strip259Cell10 : CountRectangle :=
  ⟨10, 6, ⟨(37/120), (13/42)⟩, ⟨(-1/2), 0⟩, strip259From0.certified 10 (by decide +kernel)⟩

def strip259Box0 : CountCover :=
  ⟨⟨⟨(37/120), (13/42)⟩, ⟨(-16203/10000), (-3839/5000)⟩, (4291/25000), (89919/100000), (1127/2500), (34899/50000), (4291/25000), (11971/100000), (3989057683287832647779363059815349112127020180117243192007257/3235246340323834128876788003877329926390432631427465000000000), ⟨(2309025167/5000000000), (947515321/2000000000)⟩, ⟨(-15352590746163/20000000000000), (-8864347616113/25000000000000)⟩⟩,
   [⟨⟨(37/120), (13/42)⟩, [strip259Cell0, strip259Cell1, strip259Cell2, strip259Cell3]⟩]⟩

theorem strip259Box0_checked : strip259Box0.check 16 = true := by decide +kernel

def strip259Box1 : CountCover :=
  ⟨⟨⟨(37/120), (13/42)⟩, ⟨(-76781/100000), (36433/100000)⟩, (10249/50000), (43917/50000), (47647/100000), (35919/50000), (10249/50000), (723/5000), (353569546860218330042182283752163479719289768109746290297017/287113495561287938138991212776646113138548473897040000000000), ⟨(2309025167/5000000000), (4759517527/10000000000)⟩, ⟨(-365440515240587/1000000000000000), (173403502061191/1000000000000000)⟩⟩,
   [⟨⟨(37/120), (4951596497938809/16000000000000000)⟩, [strip259Cell4, strip259Cell5, strip259Cell6]⟩,
    ⟨⟨(4951596497938809/16000000000000000), (13/42)⟩, [strip259Cell4, strip259Cell5, strip259Cell6, strip259Cell7]⟩]⟩

theorem strip259Box1_checked : strip259Box1.check 16 = true := by decide +kernel

def strip259Box2 : CountCover :=
  ⟨⟨⟨(37/120), (13/42)⟩, ⟨(2277/6250), (131291/100000)⟩, (424/3125), (18401/20000), (20691/50000), (13179/20000), (424/3125), (191/2000), (14699974907524668596537223197597850843612700950139/11892566775786477640233923464568487216020625000000), ⟨(2309025167/5000000000), (4713796993/10000000000)⟩, ⟨(5257650305259/31250000000000), (618879121007963/1000000000000000)⟩⟩,
   [⟨⟨(37/120), (13/42)⟩, [strip259Cell8, strip259Cell9, strip259Cell10]⟩]⟩

theorem strip259Box2_checked : strip259Box2.check 16 = true := by decide +kernel

def strip259Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip259Box0, strip259Box0_checked⟩,
   ⟨strip259Box1, strip259Box1_checked⟩,
   ⟨strip259Box2, strip259Box2_checked⟩]

end Sharp.Step16.CountPlacement
