module

public import Seventeen.Cover.Strip260

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip260Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(13/42), (87/280)⟩, ⟨(-1/2), 0⟩, strip260From0.certified 0 (by decide +kernel)⟩

def strip260Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(13/42), (87/280)⟩, ⟨(-1/2), 0⟩, strip260From0.certified 1 (by decide +kernel)⟩

def strip260Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(13/42), (87/280)⟩, ⟨0, (1/16)⟩, strip260From0.certified 2 (by decide +kernel)⟩

def strip260Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(13/42), (521/1680)⟩, ⟨(1/16), (1/8)⟩, strip260From0.certified 3 (by decide +kernel)⟩

def strip260Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(521/1680), (87/280)⟩, ⟨(1/16), (1/8)⟩, strip260From0.certified 4 (by decide +kernel)⟩

def strip260Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(13/42), (521/1680)⟩, ⟨(1/8), (3/16)⟩, strip260From0.certified 5 (by decide +kernel)⟩

def strip260Cell6 : CountRectangle :=
  ⟨6, 5, ⟨(521/1680), (87/280)⟩, ⟨(1/8), (3/16)⟩, strip260From0.certified 6 (by decide +kernel)⟩

def strip260Cell7 : CountRectangle :=
  ⟨7, 6, ⟨(13/42), (87/280)⟩, ⟨(-13/16), (-3/4)⟩, strip260From0.certified 7 (by decide +kernel)⟩

def strip260Cell8 : CountRectangle :=
  ⟨8, 6, ⟨(13/42), (87/280)⟩, ⟨(-3/4), (-1/2)⟩, strip260From0.certified 8 (by decide +kernel)⟩

def strip260Cell9 : CountRectangle :=
  ⟨9, 5, ⟨(13/42), (87/280)⟩, ⟨0, (1/2)⟩, strip260From0.certified 9 (by decide +kernel)⟩

def strip260Cell10 : CountRectangle :=
  ⟨10, 6, ⟨(13/42), (87/280)⟩, ⟨(-1/2), 0⟩, strip260From0.certified 10 (by decide +kernel)⟩

def strip260Box0 : CountCover :=
  ⟨⟨⟨(13/42), (87/280)⟩, ⟨(-19999/12500), (-9459/12500)⟩, (7163/50000), (23007/25000), (41157/100000), (13087/20000), (7163/50000), (5071/50000), (545840533887636216380102420018457835159053345327017/442587939737793411299444708964921004203270000000000), ⟨(2311486647/5000000000), (294876813/625000000)⟩, ⟨(-5897241383187/7812500000000), (-21864352193973/62500000000000)⟩⟩,
   [⟨⟨(13/42), (87/280)⟩, [strip260Cell0]⟩]⟩

theorem strip260Box0_checked : strip260Box0.check 17 = true := by decide +kernel

def strip260Box1 : CountCover :=
  ⟨⟨⟨(13/42), (87/280)⟩, ⟨(-75673/100000), (443/1250)⟩, (17223/100000), (90397/100000), (43113/100000), (33503/50000), (17223/100000), (6093/50000), (34076191599503516092228125884409032823391270545813969507/27660134127755678376464873937750343930582869820000000000), ⟨(2311486647/5000000000), (4736054211/10000000000)⟩, ⟨(-358391430309003/1000000000000000), (2098072015473/12500000000000)⟩⟩,
   [⟨⟨(13/42), (521/1680)⟩, [strip260Cell1, strip260Cell2, strip260Cell3, strip260Cell5, strip260Cell7, strip260Cell8]⟩,
    ⟨⟨(521/1680), (87/280)⟩, [strip260Cell1, strip260Cell2, strip260Cell4, strip260Cell6, strip260Cell7, strip260Cell8]⟩]⟩

theorem strip260Box1_checked : strip260Box1.check 17 = true := by decide +kernel

def strip260Box2 : CountCover :=
  ⟨⟨⟨(13/42), (87/280)⟩, ⟨(35439/100000), (3003/2500)⟩, (267/2500), (93973/100000), (37299/100000), (61783/100000), (267/2500), (1919/25000), (14350381803341941978101272603607841845713083129891/11617789134659481679553369660379637480710000000000), ⟨(2311486647/5000000000), (2347622581/5000000000)⟩, ⟨(81916775283033/500000000000000), (7049910610743/12500000000000)⟩⟩,
   [⟨⟨(13/42), (87/280)⟩, [strip260Cell9, strip260Cell10]⟩]⟩

theorem strip260Box2_checked : strip260Box2.check 17 = true := by decide +kernel

def strip260Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip260Box0, strip260Box0_checked⟩,
   ⟨strip260Box1, strip260Box1_checked⟩,
   ⟨strip260Box2, strip260Box2_checked⟩]

end Sharp.Seventeen.CountPlacement
