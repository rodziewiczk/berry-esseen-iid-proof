module

public import Eighteen.Cover.Strip248

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip248Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(31/105), (83/280)⟩, ⟨(-3/4), (-1/2)⟩, strip248From0.certified 0 (by decide +kernel)⟩

def strip248Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(31/105), (83/280)⟩, ⟨(-1/2), (-3/8)⟩, strip248From0.certified 1 (by decide +kernel)⟩

def strip248Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(31/105), (83/280)⟩, ⟨(-3/8), (-1/4)⟩, strip248From0.certified 2 (by decide +kernel)⟩

def strip248Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(31/105), (83/280)⟩, ⟨(-1/4), 0⟩, strip248From0.certified 3 (by decide +kernel)⟩

def strip248Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(31/105), (83/280)⟩, ⟨(-1/2), 0⟩, strip248From0.certified 4 (by decide +kernel)⟩

def strip248Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(31/105), (83/280)⟩, ⟨0, (1/8)⟩, strip248From0.certified 5 (by decide +kernel)⟩

def strip248Cell6 : CountRectangle :=
  ⟨6, 5, ⟨(31/105), (71/240)⟩, ⟨(1/8), (3/16)⟩, strip248From0.certified 6 (by decide +kernel)⟩

def strip248Cell7 : CountRectangle :=
  ⟨7, 5, ⟨(71/240), (83/280)⟩, ⟨(1/8), (3/16)⟩, strip248From0.certified 7 (by decide +kernel)⟩

def strip248Cell8 : CountRectangle :=
  ⟨8, 6, ⟨(31/105), (83/280)⟩, ⟨(-13/16), (-3/4)⟩, strip248From0.certified 8 (by decide +kernel)⟩

def strip248Cell9 : CountRectangle :=
  ⟨9, 5, ⟨(31/105), (83/280)⟩, ⟨(1/4), (1/2)⟩, strip248From0.certified 9 (by decide +kernel)⟩

def strip248Cell10 : CountRectangle :=
  ⟨10, 5, ⟨(31/105), (83/280)⟩, ⟨0, (1/2)⟩, strip248From0.certified 10 (by decide +kernel)⟩

def strip248Cell11 : CountRectangle :=
  ⟨11, 6, ⟨(31/105), (83/280)⟩, ⟨(-1/2), 0⟩, strip248From0.certified 11 (by decide +kernel)⟩

def strip248Box0 : CountCover :=
  ⟨⟨⟨(31/105), (83/280)⟩, ⟨(-183953/100000), (-37869/50000)⟩, (11003/50000), (11097/12500), (3009/6250), (73323/100000), (11003/50000), (14419/100000), (154456223829511727039410808905690715686732443846009431579578607/122420022078697726756277070408661750700622554277512200000000000), ⟨(1140374287/2500000000), (4698768233/10000000000)⟩, ⟨(-864352512765049/1000000000000000), (-43184833874403/125000000000000)⟩⟩,
   [⟨⟨(31/105), (83/280)⟩, [strip248Cell0, strip248Cell1, strip248Cell2, strip248Cell3]⟩]⟩

theorem strip248Box0_checked : strip248Box0.check 18 = true := by decide +kernel

def strip248Box1 : CountCover :=
  ⟨⟨⟨(31/105), (83/280)⟩, ⟨(-75739/100000), (8119/25000)⟩, (2039/12500), (22913/25000), (42219/100000), (16707/25000), (2039/12500), (5407/50000), (248001604556869252918904697978663559710440685333791033824774853/195521184291522197830312467815968105339690606770728800000000000), ⟨(1140374287/2500000000), (932997097/2000000000)⟩, ⟨(-70664267129683/200000000000000), (7575003430543/50000000000000)⟩⟩,
   [⟨⟨(31/105), (71/240)⟩, [strip248Cell4, strip248Cell5, strip248Cell6, strip248Cell8, strip248Cell9]⟩,
    ⟨⟨(71/240), (83/280)⟩, [strip248Cell4, strip248Cell5, strip248Cell7, strip248Cell8, strip248Cell9]⟩]⟩

theorem strip248Box1_checked : strip248Box1.check 18 = true := by decide +kernel

def strip248Box2 : CountCover :=
  ⟨⟨⟨(31/105), (83/280)⟩, ⟨(1299/4000), (61629/50000)⟩, (5349/50000), (23621/25000), (37801/100000), (63209/100000), (5349/50000), (3613/50000), (13872170568240013745770022550315039096422186092075879/10899050314239521043255067308196305950533400000000000), ⟨(1140374287/2500000000), (578929517/1250000000)⟩, ⟨(1481346198813/10000000000000), (35678847203193/62500000000000)⟩⟩,
   [⟨⟨(31/105), (83/280)⟩, [strip248Cell10, strip248Cell11]⟩]⟩

theorem strip248Box2_checked : strip248Box2.check 18 = true := by decide +kernel

def strip248Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip248Box0, strip248Box0_checked⟩,
   ⟨strip248Box1, strip248Box1_checked⟩,
   ⟨strip248Box2, strip248Box2_checked⟩]

end Sharp.Eighteen.CountPlacement
