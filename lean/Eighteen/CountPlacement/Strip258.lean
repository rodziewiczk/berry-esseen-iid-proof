module

public import Eighteen.Cover.Strip258

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip258Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(43/140), (37/120)⟩, ⟨(-1/2), 0⟩, strip258From0.certified 0 (by decide +kernel)⟩

def strip258Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(43/140), (37/120)⟩, ⟨0, (1/16)⟩, strip258From0.certified 1 (by decide +kernel)⟩

def strip258Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(43/140), (517/1680)⟩, ⟨(1/16), (1/8)⟩, strip258From0.certified 2 (by decide +kernel)⟩

def strip258Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(517/1680), (37/120)⟩, ⟨(1/16), (1/8)⟩, strip258From0.certified 3 (by decide +kernel)⟩

def strip258Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(43/140), (517/1680)⟩, ⟨(1/8), (3/16)⟩, strip258From0.certified 4 (by decide +kernel)⟩

def strip258Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(517/1680), (37/120)⟩, ⟨(1/8), (3/16)⟩, strip258From0.certified 5 (by decide +kernel)⟩

def strip258Cell6 : CountRectangle :=
  ⟨6, 6, ⟨(2767326789994919/9000000000000000), (37/120)⟩, ⟨(-13/16), (-3/4)⟩, strip258From0.certified 6 (by decide +kernel)⟩

def strip258Cell7 : CountRectangle :=
  ⟨7, 5, ⟨(43/140), (3100118310515213/10080000000000000)⟩, ⟨(5/32), (3/16)⟩, strip258From0.certified 7 (by decide +kernel)⟩

def strip258Cell8 : CountRectangle :=
  ⟨8, 5, ⟨(3100118310515213/10080000000000000), (221731187216459/720000000000000)⟩, ⟨(5/32), (3/16)⟩, strip258From0.certified 8 (by decide +kernel)⟩

def strip258Cell9 : CountRectangle :=
  ⟨9, 6, ⟨(43/140), (1033/3360)⟩, ⟨(-13/16), (-25/32)⟩, strip258From0.certified 9 (by decide +kernel)⟩

def strip258Cell10 : CountRectangle :=
  ⟨10, 6, ⟨(1033/3360), (517/1680)⟩, ⟨(-13/16), (-25/32)⟩, strip258From0.certified 10 (by decide +kernel)⟩

def strip258Cell11 : CountRectangle :=
  ⟨11, 6, ⟨(43/140), (517/1680)⟩, ⟨(-25/32), (-3/4)⟩, strip258From0.certified 11 (by decide +kernel)⟩

def strip258Cell12 : CountRectangle :=
  ⟨12, 6, ⟨(517/1680), (69/224)⟩, ⟨(-13/16), (-25/32)⟩, strip258From0.certified 12 (by decide +kernel)⟩

def strip258Cell13 : CountRectangle :=
  ⟨13, 6, ⟨(69/224), (37/120)⟩, ⟨(-13/16), (-25/32)⟩, strip258From0.certified 13 (by decide +kernel)⟩

def strip258Cell14 : CountRectangle :=
  ⟨14, 6, ⟨(517/1680), (37/120)⟩, ⟨(-25/32), (-3/4)⟩, strip258From0.certified 14 (by decide +kernel)⟩

def strip258Cell15 : CountRectangle :=
  ⟨15, 6, ⟨(43/140), (37/120)⟩, ⟨(-3/4), (-1/2)⟩, strip258From0.certified 15 (by decide +kernel)⟩

def strip258Cell16 : CountRectangle :=
  ⟨16, 6, ⟨(43/140), (37/120)⟩, ⟨(-1/2), 0⟩, strip258From16.certified 0 (by decide +kernel)⟩

def strip258Cell17 : CountRectangle :=
  ⟨17, 6, ⟨(43/140), (37/120)⟩, ⟨(-1/2), 0⟩, strip258From16.certified 1 (by decide +kernel)⟩

def strip258Cell18 : CountRectangle :=
  ⟨18, 6, ⟨(43/140), (37/120)⟩, ⟨0, (1/2)⟩, strip258From16.certified 2 (by decide +kernel)⟩

def strip258Box0 : CountCover :=
  ⟨⟨⟨(43/140), (37/120)⟩, ⟨(-36339/20000), (-37627/50000)⟩, (16687/100000), (45659/50000), (42889/100000), (33597/50000), (16687/100000), (2327/20000), (1942169669567029110241666064234191115020564257531/1569205633361268805551325849529322630890000000000), ⟨(4613091397/10000000000), (4717355663/10000000000)⟩, ⟨(-171423987437757/200000000000000), (-173576789994919/500000000000000)⟩⟩,
   [⟨⟨(43/140), (2767326789994919/9000000000000000)⟩, [strip258Cell0, strip258Cell1, strip258Cell2, strip258Cell4]⟩,
    ⟨⟨(2767326789994919/9000000000000000), (517/1680)⟩, [strip258Cell0, strip258Cell1, strip258Cell2, strip258Cell4, strip258Cell6]⟩,
    ⟨⟨(517/1680), (37/120)⟩, [strip258Cell0, strip258Cell1, strip258Cell3, strip258Cell5, strip258Cell6]⟩]⟩

theorem strip258Box0_checked : strip258Box0.check 18 = true := by decide +kernel

def strip258Box1 : CountCover :=
  ⟨⟨⟨(43/140), (37/120)⟩, ⟨(-15051/20000), (16399/50000)⟩, (9219/50000), (45181/50000), (21631/50000), (16747/25000), (9219/50000), (2553/20000), (2500337688855564872507581480395435014872304803677397/2022335005261997327075232141891958893271680000000000), ⟨(4613091397/10000000000), (945531009/2000000000)⟩, ⟨(-14231187216459/40000000000000), (15505763016591/100000000000000)⟩⟩,
   [⟨⟨(43/140), (1033/3360)⟩, [strip258Cell7, strip258Cell9, strip258Cell11, strip258Cell15, strip258Cell16]⟩,
    ⟨⟨(1033/3360), (3100118310515213/10080000000000000)⟩, [strip258Cell7, strip258Cell10, strip258Cell11, strip258Cell15, strip258Cell16]⟩,
    ⟨⟨(3100118310515213/10080000000000000), (517/1680)⟩, [strip258Cell8, strip258Cell10, strip258Cell11, strip258Cell15, strip258Cell16]⟩,
    ⟨⟨(517/1680), (221731187216459/720000000000000)⟩, [strip258Cell8, strip258Cell12, strip258Cell14, strip258Cell15, strip258Cell16]⟩,
    ⟨⟨(221731187216459/720000000000000), (69/224)⟩, [strip258Cell12, strip258Cell14, strip258Cell15, strip258Cell16]⟩,
    ⟨⟨(69/224), (37/120)⟩, [strip258Cell13, strip258Cell14, strip258Cell15, strip258Cell16]⟩]⟩

theorem strip258Box1_checked : strip258Box1.check 18 = true := by decide +kernel

def strip258Box2 : CountCover :=
  ⟨⟨⟨(43/140), (37/120)⟩, ⟨(32797/100000), (29059/25000)⟩, (9587/100000), (94863/100000), (17777/50000), (6027/10000), (9587/100000), (6881/100000), (7208467422890331941714778933587949425901441903683279/5804844611024048155264653475700338684995360000000000), ⟨(4613091397/10000000000), (4675360949/10000000000)⟩, ⟨(151295558547409/1000000000000000), (135861313816991/250000000000000)⟩⟩,
   [⟨⟨(43/140), (37/120)⟩, [strip258Cell17, strip258Cell18]⟩]⟩

theorem strip258Box2_checked : strip258Box2.check 18 = true := by decide +kernel

def strip258Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip258Box0, strip258Box0_checked⟩,
   ⟨strip258Box1, strip258Box1_checked⟩,
   ⟨strip258Box2, strip258Box2_checked⟩]

end Sharp.Eighteen.CountPlacement
