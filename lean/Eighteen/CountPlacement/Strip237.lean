module

public import Eighteen.Cover.Strip237

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip237Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(79/280), (95/336)⟩, ⟨(-25/32), (-3/4)⟩, strip237From0.certified 0 (by decide +kernel)⟩

def strip237Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(95/336), (17/60)⟩, ⟨(-25/32), (-3/4)⟩, strip237From0.certified 1 (by decide +kernel)⟩

def strip237Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(79/280), (95/336)⟩, ⟨(-3/4), (-11/16)⟩, strip237From0.certified 2 (by decide +kernel)⟩

def strip237Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(95/336), (17/60)⟩, ⟨(-3/4), (-11/16)⟩, strip237From0.certified 3 (by decide +kernel)⟩

def strip237Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(79/280), (17/60)⟩, ⟨(-11/16), (-5/8)⟩, strip237From0.certified 4 (by decide +kernel)⟩

def strip237Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(79/280), (17/60)⟩, ⟨(-5/8), (-1/2)⟩, strip237From0.certified 5 (by decide +kernel)⟩

def strip237Cell6 : CountRectangle :=
  ⟨6, 5, ⟨(79/280), (17/60)⟩, ⟨(-1/2), (-3/8)⟩, strip237From0.certified 6 (by decide +kernel)⟩

def strip237Cell7 : CountRectangle :=
  ⟨7, 5, ⟨(79/280), (95/336)⟩, ⟨(-3/8), (-5/16)⟩, strip237From0.certified 7 (by decide +kernel)⟩

def strip237Cell8 : CountRectangle :=
  ⟨8, 5, ⟨(95/336), (17/60)⟩, ⟨(-3/8), (-5/16)⟩, strip237From0.certified 8 (by decide +kernel)⟩

def strip237Cell9 : CountRectangle :=
  ⟨9, 5, ⟨(79/280), (17/60)⟩, ⟨(-5/16), (-1/4)⟩, strip237From0.certified 9 (by decide +kernel)⟩

def strip237Cell10 : CountRectangle :=
  ⟨10, 5, ⟨(1018500971192929/3600000000000000), (17/60)⟩, ⟨(-1/4), 0⟩, strip237From0.certified 10 (by decide +kernel)⟩

def strip237Cell11 : CountRectangle :=
  ⟨11, 5, ⟨(79/280), (17/60)⟩, ⟨(-1/2), 0⟩, strip237From0.certified 11 (by decide +kernel)⟩

def strip237Cell12 : CountRectangle :=
  ⟨12, 5, ⟨(79/280), (17/60)⟩, ⟨0, (1/4)⟩, strip237From0.certified 12 (by decide +kernel)⟩

def strip237Cell13 : CountRectangle :=
  ⟨13, 5, ⟨(79/280), (17/60)⟩, ⟨0, (1/4)⟩, strip237From0.certified 13 (by decide +kernel)⟩

def strip237Cell14 : CountRectangle :=
  ⟨14, 5, ⟨(79/280), (17/60)⟩, ⟨(1/4), (1/2)⟩, strip237From0.certified 14 (by decide +kernel)⟩

def strip237Cell15 : CountRectangle :=
  ⟨15, 6, ⟨(79/280), (17/60)⟩, ⟨(-1/2), 0⟩, strip237From0.certified 15 (by decide +kernel)⟩

def strip237Box0 : CountCover :=
  ⟨⟨⟨(79/280), (17/60)⟩, ⟨(-184441/100000), (-15221/20000)⟩, (24007/100000), (4401/5000), (12829/25000), (77197/100000), (24007/100000), (2971/20000), (64155354173954842470116437446205271495278722259832238205117/49614424261677139829033659650493354159215842062475000000000), ⟨(4500425149/10000000000), (4651803713/10000000000)⟩, ⟨(-857983328629433/1000000000000000), (-68500971192929/200000000000000)⟩⟩,
   [⟨⟨(79/280), (95/336)⟩, [strip237Cell0, strip237Cell2, strip237Cell4, strip237Cell5, strip237Cell6, strip237Cell7, strip237Cell9]⟩,
    ⟨⟨(95/336), (1018500971192929/3600000000000000)⟩, [strip237Cell1, strip237Cell3, strip237Cell4, strip237Cell5, strip237Cell6, strip237Cell8, strip237Cell9]⟩,
    ⟨⟨(1018500971192929/3600000000000000), (17/60)⟩, [strip237Cell1, strip237Cell3, strip237Cell4, strip237Cell5, strip237Cell6, strip237Cell8, strip237Cell9, strip237Cell10]⟩]⟩

theorem strip237Box0_checked : strip237Box0.check 18 = true := by decide +kernel

def strip237Box1 : CountCover :=
  ⟨⟨⟨(79/280), (17/60)⟩, ⟨(-38053/50000), (32231/100000)⟩, (4289/25000), (91457/100000), (44273/100000), (3467/5000), (4289/25000), (10763/100000), (13466315341562423483504854395393530705673738340197386634101479/10325902072576745202660003462738148144479854239098450000000000), ⟨(4500425149/10000000000), (922142433/2000000000)⟩, ⟨(-35090286002949/100000000000000), (29721572758023/200000000000000)⟩⟩,
   [⟨⟨(79/280), (17/60)⟩, [strip237Cell11, strip237Cell12]⟩]⟩

theorem strip237Box1_checked : strip237Box1.check 18 = true := by decide +kernel

def strip237Box2 : CountCover :=
  ⟨⟨⟨(79/280), (17/60)⟩, ⟨(3223/10000), (136769/100000)⟩, (1637/12500), (1871/2000), (5279/12500), (67917/100000), (1637/12500), (1031/12500), (203614320013368490608299196790440852229236917/155785828147561273242925860110650125000000000), ⟨(4500425149/10000000000), (4586186991/10000000000)⟩, ⟨(14504870255227/100000000000000), (627248208572079/1000000000000000)⟩⟩,
   [⟨⟨(79/280), (17/60)⟩, [strip237Cell13, strip237Cell14, strip237Cell15]⟩]⟩

theorem strip237Box2_checked : strip237Box2.check 18 = true := by decide +kernel

def strip237Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip237Box0, strip237Box0_checked⟩,
   ⟨strip237Box1, strip237Box1_checked⟩,
   ⟨strip237Box2, strip237Box2_checked⟩]

end Sharp.Eighteen.CountPlacement
