module

public import Eighteen.Cover.Strip251

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip251Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(251/840), (3/10)⟩, ⟨(-1/2), (-3/8)⟩, strip251From0.certified 0 (by decide +kernel)⟩

def strip251Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(251/840), (3/10)⟩, ⟨(-3/8), (-1/4)⟩, strip251From0.certified 1 (by decide +kernel)⟩

def strip251Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(251/840), (3/10)⟩, ⟨(-1/4), 0⟩, strip251From0.certified 2 (by decide +kernel)⟩

def strip251Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(251/840), (503/1680)⟩, ⟨0, (1/16)⟩, strip251From0.certified 3 (by decide +kernel)⟩

def strip251Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(503/1680), (3/10)⟩, ⟨0, (1/16)⟩, strip251From0.certified 4 (by decide +kernel)⟩

def strip251Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(251/840), (3/10)⟩, ⟨0, (1/8)⟩, strip251From0.certified 5 (by decide +kernel)⟩

def strip251Cell6 : CountRectangle :=
  ⟨6, 5, ⟨(251/840), (503/1680)⟩, ⟨(1/8), (3/16)⟩, strip251From0.certified 6 (by decide +kernel)⟩

def strip251Cell7 : CountRectangle :=
  ⟨7, 5, ⟨(503/1680), (3/10)⟩, ⟨(1/8), (3/16)⟩, strip251From0.certified 7 (by decide +kernel)⟩

def strip251Cell8 : CountRectangle :=
  ⟨8, 5, ⟨(251/840), (3/10)⟩, ⟨(3/16), (1/4)⟩, strip251From0.certified 8 (by decide +kernel)⟩

def strip251Cell9 : CountRectangle :=
  ⟨9, 5, ⟨(251/840), (3/10)⟩, ⟨(1/4), (1/2)⟩, strip251From0.certified 9 (by decide +kernel)⟩

def strip251Cell10 : CountRectangle :=
  ⟨10, 6, ⟨(251/840), (3/10)⟩, ⟨(-1/2), 0⟩, strip251From0.certified 10 (by decide +kernel)⟩

def strip251Cell11 : CountRectangle :=
  ⟨11, 6, ⟨(251/840), (3/10)⟩, ⟨(-1/2), 0⟩, strip251From0.certified 11 (by decide +kernel)⟩

def strip251Box0 : CountCover :=
  ⟨⟨⟨(251/840), (3/10)⟩, ⟨(-183641/100000), (-4719/6250)⟩, (10741/50000), (5561/6250), (23743/50000), (18093/25000), (10741/50000), (1789/12500), (415774446161876188070082172968628740435344771149299138121099/331722727148604889467114341186137248074781665414425000000000), ⟨(4577361601/10000000000), (7537587/16000000)⟩, ⟨(-1384210014267/1600000000000), (-21600569395119/62500000000000)⟩⟩,
   [⟨⟨(251/840), (503/1680)⟩, [strip251Cell0, strip251Cell1, strip251Cell2, strip251Cell3]⟩,
    ⟨⟨(503/1680), (3/10)⟩, [strip251Cell0, strip251Cell1, strip251Cell2, strip251Cell4]⟩]⟩

theorem strip251Box0_checked : strip251Box0.check 18 = true := by decide +kernel

def strip251Box1 : CountCover :=
  ⟨⟨⟨(251/840), (3/10)⟩, ⟨(-15101/20000), (32631/100000)⟩, (1973/12500), (91849/100000), (5181/12500), (16487/25000), (1973/12500), (10663/100000), (25766325986446152250619857098317758927193643607037481590559/20453898324813166486408306847780911055658437670050000000000), ⟨(4577361601/10000000000), (233863683/500000000)⟩, ⟨(-3531575476983/10000000000000), (7631205839973/50000000000000)⟩⟩,
   [⟨⟨(251/840), (503/1680)⟩, [strip251Cell5, strip251Cell6, strip251Cell8, strip251Cell9, strip251Cell10]⟩,
    ⟨⟨(503/1680), (3/10)⟩, [strip251Cell5, strip251Cell7, strip251Cell8, strip251Cell9, strip251Cell10]⟩]⟩

theorem strip251Box1_checked : strip251Box1.check 18 = true := by decide +kernel

def strip251Box2 : CountCover :=
  ⟨⟨⟨(251/840), (3/10)⟩, ⟨(3263/10000), (12011/10000)⟩, (5071/50000), (94689/100000), (18343/50000), (15509/25000), (5071/50000), (6993/100000), (3066483796862296869261984643459859615954707704009/2426976646947117682275061731977855722862500000000), ⟨(4577361601/10000000000), (4643645599/10000000000)⟩, ⟨(14935930904063/100000000000000), (55774827289589/100000000000000)⟩⟩,
   [⟨⟨(251/840), (3/10)⟩, [strip251Cell11]⟩]⟩

theorem strip251Box2_checked : strip251Box2.check 18 = true := by decide +kernel

def strip251Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip251Box0, strip251Box0_checked⟩,
   ⟨strip251Box1, strip251Box1_checked⟩,
   ⟨strip251Box2, strip251Box2_checked⟩]

end Sharp.Eighteen.CountPlacement
