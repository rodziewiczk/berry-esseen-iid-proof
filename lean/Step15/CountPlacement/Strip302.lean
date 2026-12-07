module

public import Step15.Cover.Strip302

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip302Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(151/420), (101/280)⟩, ⟨(-1/2), 0⟩, strip302From0.certified 0 (by decide +kernel)⟩

def strip302Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(151/420), (101/280)⟩, ⟨0, (1/2)⟩, strip302From0.certified 1 (by decide +kernel)⟩

def strip302Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(151/420), (101/280)⟩, ⟨0, (1/8)⟩, strip302From0.certified 2 (by decide +kernel)⟩

def strip302Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(151/420), (121/336)⟩, ⟨(1/8), (5/32)⟩, strip302From0.certified 3 (by decide +kernel)⟩

def strip302Cell4 : CountRectangle :=
  ⟨4, 6, ⟨(151/420), (121/336)⟩, ⟨(-27/32), (-13/16)⟩, strip302From0.certified 4 (by decide +kernel)⟩

def strip302Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(121/336), (101/280)⟩, ⟨(1/8), (5/32)⟩, strip302From0.certified 5 (by decide +kernel)⟩

def strip302Cell6 : CountRectangle :=
  ⟨6, 6, ⟨(121/336), (101/280)⟩, ⟨(-27/32), (-13/16)⟩, strip302From0.certified 6 (by decide +kernel)⟩

def strip302Cell7 : CountRectangle :=
  ⟨7, 6, ⟨(151/420), (101/280)⟩, ⟨(-13/16), (-3/4)⟩, strip302From0.certified 7 (by decide +kernel)⟩

def strip302Cell8 : CountRectangle :=
  ⟨8, 6, ⟨(151/420), (101/280)⟩, ⟨(-3/4), (-1/2)⟩, strip302From0.certified 8 (by decide +kernel)⟩

def strip302Cell9 : CountRectangle :=
  ⟨9, 6, ⟨(151/420), (101/280)⟩, ⟨(-1/2), 0⟩, strip302From0.certified 9 (by decide +kernel)⟩

def strip302Cell10 : CountRectangle :=
  ⟨10, 6, ⟨(151/420), (101/280)⟩, ⟨(-1/2), 0⟩, strip302From0.certified 10 (by decide +kernel)⟩

def strip302Box0 : CountCover :=
  ⟨⟨⟨(151/420), (101/280)⟩, ⟨(-148273/100000), (-76753/100000)⟩, (581/5000), (91937/100000), (19291/50000), (2307/4000), (581/5000), (4989/50000), (448806594761/400000000000), ⟨(4798608547/10000000000), (1220517709/2500000000)⟩, ⟨(-180969822266557/250000000000000), (-368307601807891/1000000000000000)⟩⟩,
   [⟨⟨(151/420), (101/280)⟩, [strip302Cell0, strip302Cell1]⟩]⟩

theorem strip302Box0_checked : strip302Box0.check 15 = true := by decide +kernel

def strip302Box1 : CountCover :=
  ⟨⟨⟨(151/420), (101/280)⟩, ⟨(-38377/50000), (40427/100000)⟩, (73/500), (44943/50000), (8133/20000), (30281/50000), (73/500), (12467/100000), (448806594761/400000000000), ⟨(4798608547/10000000000), (4902375171/10000000000)⟩, ⟨(-188138451937467/500000000000000), (198188321038017/1000000000000000)⟩⟩,
   [⟨⟨(151/420), (121/336)⟩, [strip302Cell2, strip302Cell3, strip302Cell4, strip302Cell7, strip302Cell8, strip302Cell9]⟩,
    ⟨⟨(121/336), (101/280)⟩, [strip302Cell2, strip302Cell5, strip302Cell6, strip302Cell7, strip302Cell8, strip302Cell9]⟩]⟩

theorem strip302Box1_checked : strip302Box1.check 15 = true := by decide +kernel

def strip302Box2 : CountCover :=
  ⟨⟨⟨(151/420), (101/280)⟩, ⟨(20213/50000), (106003/100000)⟩, (521/6250), (5883/6250), (7001/20000), (54107/100000), (521/6250), (181/2500), (448806594761/400000000000), ⟨(4798608547/10000000000), (485959693/1000000000)⟩, ⟨(96994274560511/500000000000000), (51513185337079/100000000000000)⟩⟩,
   [⟨⟨(151/420), (101/280)⟩, [strip302Cell10]⟩]⟩

theorem strip302Box2_checked : strip302Box2.check 15 = true := by decide +kernel

def strip302Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip302Box0, strip302Box0_checked⟩,
   ⟨strip302Box1, strip302Box1_checked⟩,
   ⟨strip302Box2, strip302Box2_checked⟩]

end Sharp.Step15.CountPlacement
