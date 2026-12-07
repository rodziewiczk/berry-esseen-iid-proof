module

public import Eighteen.Cover.Strip227

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip227Cell0 : CountRectangle :=
  ⟨0, 4, ⟨(227/840), (19/70)⟩, ⟨0, (1/4)⟩, strip227From0.certified 0 (by decide +kernel)⟩

def strip227Cell1 : CountRectangle :=
  ⟨1, 4, ⟨(227/840), (19/70)⟩, ⟨(1/4), (1/2)⟩, strip227From0.certified 1 (by decide +kernel)⟩

def strip227Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(227/840), (19/70)⟩, ⟨(-1/2), 0⟩, strip227From0.certified 2 (by decide +kernel)⟩

def strip227Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(227/840), (19/70)⟩, ⟨(-1/2), (-3/8)⟩, strip227From0.certified 3 (by decide +kernel)⟩

def strip227Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(227/840), (19/70)⟩, ⟨(-3/8), (-5/16)⟩, strip227From0.certified 4 (by decide +kernel)⟩

def strip227Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(227/840), (19/70)⟩, ⟨(-5/16), (-1/4)⟩, strip227From0.certified 5 (by decide +kernel)⟩

def strip227Cell6 : CountRectangle :=
  ⟨6, 5, ⟨(227/840), (19/70)⟩, ⟨(-1/4), 0⟩, strip227From0.certified 6 (by decide +kernel)⟩

def strip227Cell7 : CountRectangle :=
  ⟨7, 5, ⟨(227/840), (19/70)⟩, ⟨0, (1/8)⟩, strip227From0.certified 7 (by decide +kernel)⟩

def strip227Cell8 : CountRectangle :=
  ⟨8, 5, ⟨(227/840), (19/70)⟩, ⟨0, (1/2)⟩, strip227From0.certified 8 (by decide +kernel)⟩

def strip227Box0 : CountCover :=
  ⟨⟨⟨(227/840), (19/70)⟩, ⟨(-167407/100000), (-76661/100000)⟩, (881/6250), (93169/100000), (349/800), (7029/10000), (881/6250), (1051/12500), (11230418617912609201436950729518847416818245604951/8355230423134071056733219716692314225947500000000), ⟨(888165451/2000000000), (453416159/1000000000)⟩, ⟨(-75905038929713/100000000000000), (-68087651639111/200000000000000)⟩⟩,
   [⟨⟨(227/840), (19/70)⟩, [strip227Cell0, strip227Cell1, strip227Cell2]⟩]⟩

theorem strip227Box0_checked : strip227Box0.check 18 = true := by decide +kernel

def strip227Box1 : CountCover :=
  ⟨⟨⟨(227/840), (19/70)⟩, ⟨(-38331/50000), (1593/5000)⟩, (307/1250), (17593/20000), (1311/2500), (3857/5000), (307/1250), (453/3125), (6192547051536782693416286895058579350751981181174796330669/4667145669196011655007599608948826058835395577775000000000), ⟨(888165451/2000000000), (2298910321/5000000000)⟩, ⟨(-88119531514251/250000000000000), (3662164141353/25000000000000)⟩⟩,
   [⟨⟨(227/840), (19/70)⟩, [strip227Cell3, strip227Cell4, strip227Cell5, strip227Cell6, strip227Cell7]⟩]⟩

theorem strip227Box1_checked : strip227Box1.check 18 = true := by decide +kernel

def strip227Box2 : CountCover :=
  ⟨⟨⟨(227/840), (19/70)⟩, ⟨(31859/100000), (133473/100000)⟩, (599/5000), (47077/50000), (41253/100000), (33947/50000), (599/5000), (7191/100000), (24784482628653471486274844384621710771485807131401/18397230932165748305419516295183178048978750000000), ⟨(888165451/2000000000), (4521179687/10000000000)⟩, ⟨(28296063103409/200000000000000), (603455416362951/1000000000000000)⟩⟩,
   [⟨⟨(227/840), (19/70)⟩, [strip227Cell8]⟩]⟩

theorem strip227Box2_checked : strip227Box2.check 18 = true := by decide +kernel

def strip227Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip227Box0, strip227Box0_checked⟩,
   ⟨strip227Box1, strip227Box1_checked⟩,
   ⟨strip227Box2, strip227Box2_checked⟩]

end Sharp.Eighteen.CountPlacement
