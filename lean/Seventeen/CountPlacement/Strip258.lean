module

public import Seventeen.Cover.Strip258

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip258Cell0 : CountRectangle :=
  ⟨0, 4, ⟨(43/140), (37/120)⟩, ⟨(1/4), (1/2)⟩, strip258From0.certified 0 (by decide +kernel)⟩

def strip258Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(43/140), (37/120)⟩, ⟨(-1/2), 0⟩, strip258From0.certified 1 (by decide +kernel)⟩

def strip258Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(43/140), (37/120)⟩, ⟨(-1/2), 0⟩, strip258From0.certified 2 (by decide +kernel)⟩

def strip258Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(43/140), (37/120)⟩, ⟨0, (1/16)⟩, strip258From0.certified 3 (by decide +kernel)⟩

def strip258Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(43/140), (517/1680)⟩, ⟨(1/16), (1/8)⟩, strip258From0.certified 4 (by decide +kernel)⟩

def strip258Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(517/1680), (37/120)⟩, ⟨(1/16), (1/8)⟩, strip258From0.certified 5 (by decide +kernel)⟩

def strip258Cell6 : CountRectangle :=
  ⟨6, 5, ⟨(43/140), (517/1680)⟩, ⟨(1/8), (3/16)⟩, strip258From0.certified 6 (by decide +kernel)⟩

def strip258Cell7 : CountRectangle :=
  ⟨7, 5, ⟨(517/1680), (37/120)⟩, ⟨(1/8), (3/16)⟩, strip258From0.certified 7 (by decide +kernel)⟩

def strip258Cell8 : CountRectangle :=
  ⟨8, 6, ⟨(43/140), (37/120)⟩, ⟨(-13/16), (-3/4)⟩, strip258From0.certified 8 (by decide +kernel)⟩

def strip258Cell9 : CountRectangle :=
  ⟨9, 6, ⟨(43/140), (37/120)⟩, ⟨(-3/4), (-1/2)⟩, strip258From0.certified 9 (by decide +kernel)⟩

def strip258Cell10 : CountRectangle :=
  ⟨10, 5, ⟨(43/140), (37/120)⟩, ⟨0, (1/2)⟩, strip258From0.certified 10 (by decide +kernel)⟩

def strip258Cell11 : CountRectangle :=
  ⟨11, 6, ⟨(43/140), (37/120)⟩, ⟨(-1/2), 0⟩, strip258From0.certified 11 (by decide +kernel)⟩

def strip258Box0 : CountCover :=
  ⟨⟨⟨(43/140), (37/120)⟩, ⟨(-19999/12500), (-9459/12500)⟩, (14337/100000), (92061/100000), (41301/100000), (329/500), (14337/100000), (10043/100000), (14338389663517317815547714233550389081690237426779/11572074677554702151069793471749942607200000000000), ⟨(4613091397/10000000000), (1177118883/2500000000)⟩, ⟨(-23541200541117/31250000000000), (-43635231524223/125000000000000)⟩⟩,
   [⟨⟨(43/140), (37/120)⟩, [strip258Cell0, strip258Cell1]⟩]⟩

theorem strip258Box0_checked : strip258Box0.check 17 = true := by decide +kernel

def strip258Box1 : CountCover :=
  ⟨⟨⟨(43/140), (37/120)⟩, ⟨(-75673/100000), (443/1250)⟩, (17619/100000), (18047/20000), (43563/100000), (6761/10000), (17619/100000), (3071/25000), (48573410203367851953916850994709161209030372024084941438063/39272452104602503538534561032987970593402663383720000000000), ⟨(4613091397/10000000000), (591116537/1250000000)⟩, ⟨(-44731561704401/125000000000000), (261864625891/1562500000000)⟩⟩,
   [⟨⟨(43/140), (517/1680)⟩, [strip258Cell2, strip258Cell3, strip258Cell4, strip258Cell6, strip258Cell8, strip258Cell9]⟩,
    ⟨⟨(517/1680), (37/120)⟩, [strip258Cell2, strip258Cell3, strip258Cell5, strip258Cell7, strip258Cell8, strip258Cell9]⟩]⟩

theorem strip258Box1_checked : strip258Box1.check 17 = true := by decide +kernel

def strip258Box2 : CountCover :=
  ⟨⟨⟨(43/140), (37/120)⟩, ⟨(35439/100000), (60663/50000)⟩, (2721/25000), (46947/50000), (18847/50000), (6233/10000), (2721/25000), (3869/50000), (814700475476017318614562737949155464576632591225871/656447029833573419125580235152819258764640000000000), ⟨(4613091397/10000000000), (585857067/1250000000)⟩, ⟨(163483346018283/1000000000000000), (35539847255421/62500000000000)⟩⟩,
   [⟨⟨(43/140), (37/120)⟩, [strip258Cell10, strip258Cell11]⟩]⟩

theorem strip258Box2_checked : strip258Box2.check 17 = true := by decide +kernel

def strip258Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip258Box0, strip258Box0_checked⟩,
   ⟨strip258Box1, strip258Box1_checked⟩,
   ⟨strip258Box2, strip258Box2_checked⟩]

end Sharp.Seventeen.CountPlacement
