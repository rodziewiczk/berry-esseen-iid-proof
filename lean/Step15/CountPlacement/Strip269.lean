module

public import Step15.Cover.Strip269

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip269Cell0 : CountRectangle :=
  ⟨0, 4, ⟨(269/840), (9/28)⟩, ⟨0, (1/8)⟩, strip269From0.certified 0 (by decide +kernel)⟩

def strip269Cell1 : CountRectangle :=
  ⟨1, 4, ⟨(269/840), (77/240)⟩, ⟨(1/8), (3/16)⟩, strip269From0.certified 1 (by decide +kernel)⟩

def strip269Cell2 : CountRectangle :=
  ⟨2, 4, ⟨(77/240), (9/28)⟩, ⟨(1/8), (3/16)⟩, strip269From0.certified 2 (by decide +kernel)⟩

def strip269Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(269/840), (9/28)⟩, ⟨(-13/16), (-3/4)⟩, strip269From0.certified 3 (by decide +kernel)⟩

def strip269Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(269/840), (9/28)⟩, ⟨(-3/4), (-1/2)⟩, strip269From0.certified 4 (by decide +kernel)⟩

def strip269Cell5 : CountRectangle :=
  ⟨5, 4, ⟨(269/840), (9/28)⟩, ⟨0, (1/8)⟩, strip269From0.certified 5 (by decide +kernel)⟩

def strip269Cell6 : CountRectangle :=
  ⟨6, 4, ⟨(269/840), (77/240)⟩, ⟨(1/8), (5/32)⟩, strip269From0.certified 6 (by decide +kernel)⟩

def strip269Cell7 : CountRectangle :=
  ⟨7, 4, ⟨(269/840), (77/240)⟩, ⟨(5/32), (3/16)⟩, strip269From0.certified 7 (by decide +kernel)⟩

def strip269Cell8 : CountRectangle :=
  ⟨8, 4, ⟨(77/240), (9/28)⟩, ⟨(1/8), (3/16)⟩, strip269From0.certified 8 (by decide +kernel)⟩

def strip269Cell9 : CountRectangle :=
  ⟨9, 5, ⟨(269/840), (9/28)⟩, ⟨(-13/16), (-3/4)⟩, strip269From0.certified 9 (by decide +kernel)⟩

def strip269Cell10 : CountRectangle :=
  ⟨10, 5, ⟨(269/840), (9/28)⟩, ⟨(-3/4), (-1/2)⟩, strip269From0.certified 10 (by decide +kernel)⟩

def strip269Cell11 : CountRectangle :=
  ⟨11, 5, ⟨(269/840), (9/28)⟩, ⟨(-5/8), (-1/2)⟩, strip269From0.certified 11 (by decide +kernel)⟩

def strip269Cell12 : CountRectangle :=
  ⟨12, 5, ⟨(269/840), (9/28)⟩, ⟨(-1/2), (-3/8)⟩, strip269From0.certified 12 (by decide +kernel)⟩

def strip269Cell13 : CountRectangle :=
  ⟨13, 5, ⟨(269/840), (9/28)⟩, ⟨(-3/8), (-5/16)⟩, strip269From0.certified 13 (by decide +kernel)⟩

def strip269Cell14 : CountRectangle :=
  ⟨14, 5, ⟨(269/840), (9/28)⟩, ⟨(-5/16), (-1/4)⟩, strip269From0.certified 14 (by decide +kernel)⟩

def strip269Cell15 : CountRectangle :=
  ⟨15, 5, ⟨(269/840), (9/28)⟩, ⟨(-1/4), 0⟩, strip269From0.certified 15 (by decide +kernel)⟩

def strip269Cell16 : CountRectangle :=
  ⟨16, 5, ⟨(600838647035069/1875000000000000), (9/28)⟩, ⟨0, (1/8)⟩, strip269From16.certified 0 (by decide +kernel)⟩

def strip269Cell17 : CountRectangle :=
  ⟨17, 5, ⟨(269/840), (3760330871761/11718750000000)⟩, ⟨(-1/2), 0⟩, strip269From16.certified 1 (by decide +kernel)⟩

def strip269Cell18 : CountRectangle :=
  ⟨18, 5, ⟨(269/840), (9/28)⟩, ⟨0, (1/4)⟩, strip269From16.certified 2 (by decide +kernel)⟩

def strip269Cell19 : CountRectangle :=
  ⟨19, 5, ⟨(269/840), (9/28)⟩, ⟨(1/4), (1/2)⟩, strip269From16.certified 3 (by decide +kernel)⟩

def strip269Box0 : CountCover :=
  ⟨⟨⟨(269/840), (9/28)⟩, ⟨(-40357/25000), (-77343/100000)⟩, (7913/50000), (449/500), (5593/12500), (34461/50000), (7913/50000), (3013/25000), (338005847899/280000000000), ⟨(116641989/250000000), (2390935547/5000000000)⟩, ⟨(-96490985870279/125000000000000), (-9021441355227/25000000000000)⟩⟩,
   [⟨⟨(269/840), (77/240)⟩, [strip269Cell0, strip269Cell1, strip269Cell3, strip269Cell4]⟩,
    ⟨⟨(77/240), (9/28)⟩, [strip269Cell0, strip269Cell2, strip269Cell3, strip269Cell4]⟩]⟩

theorem strip269Box0_checked : strip269Box0.check 15 = true := by decide +kernel

def strip269Box1 : CountCover :=
  ⟨⟨⟨(269/840), (9/28)⟩, ⟨(-163097/100000), (-77343/100000)⟩, (17743/100000), (44301/50000), (23167/50000), (70549/100000), (17743/100000), (13007/100000), (10515073753708483665569664605189260596717165463076283032066569/8724044421204874986897843339670878163940487041788080000000000), ⟨(116641989/250000000), (959043089/2000000000)⟩, ⟨(-156417050686633/200000000000000), (-9021441355227/25000000000000)⟩⟩,
   [⟨⟨(269/840), (77/240)⟩, [strip269Cell5, strip269Cell6, strip269Cell7, strip269Cell9, strip269Cell10]⟩,
    ⟨⟨(77/240), (9/28)⟩, [strip269Cell5, strip269Cell8, strip269Cell9, strip269Cell10]⟩]⟩

theorem strip269Box1_checked : strip269Box1.check 15 = true := by decide +kernel

def strip269Box2 : CountCover :=
  ⟨⟨⟨(269/840), (9/28)⟩, ⟨(-2417/3125), (40033/100000)⟩, (22517/100000), (42729/50000), (50287/100000), (7443/10000), (22517/100000), (16667/100000), (276940484490307269184259839035032581088335624189822563555266793924757/230067570299981471903870423379191494315045281899479612870740000000000), ⟨(116641989/250000000), (603535907/1250000000)⟩, ⟨(-1458746287219/3906250000000), (24161352964931/125000000000000)⟩⟩,
   [⟨⟨(269/840), (600838647035069/1875000000000000)⟩, [strip269Cell11, strip269Cell12, strip269Cell13, strip269Cell14, strip269Cell15]⟩,
    ⟨⟨(600838647035069/1875000000000000), (9/28)⟩, [strip269Cell11, strip269Cell12, strip269Cell13, strip269Cell14, strip269Cell15, strip269Cell16]⟩]⟩

theorem strip269Box2_checked : strip269Box2.check 15 = true := by decide +kernel

def strip269Box3 : CountCover :=
  ⟨⟨⟨(269/840), (9/28)⟩, ⟨(1251/3125), (17467/12500)⟩, (1593/10000), (89799/100000), (22217/50000), (68357/100000), (1593/10000), (11689/100000), (194090371180726539306031662630104916770683005130453726525021/160875558778438484959565810412844681449262859572995000000000), ⟨(116641989/250000000), (1195649/2500000)⟩, ⟨(145919128239/781250000000), (20884401083/31250000000)⟩⟩,
   [⟨⟨(269/840), (3760330871761/11718750000000)⟩, [strip269Cell17, strip269Cell18, strip269Cell19]⟩,
    ⟨⟨(3760330871761/11718750000000), (9/28)⟩, [strip269Cell18, strip269Cell19]⟩]⟩

theorem strip269Box3_checked : strip269Box3.check 15 = true := by decide +kernel

def strip269Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip269Box0, strip269Box0_checked⟩,
   ⟨strip269Box1, strip269Box1_checked⟩,
   ⟨strip269Box2, strip269Box2_checked⟩,
   ⟨strip269Box3, strip269Box3_checked⟩]

end Sharp.Step15.CountPlacement
