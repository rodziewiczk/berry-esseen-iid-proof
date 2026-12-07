module

public import Step15.Cover.Strip299

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip299Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(299/840), (5/14)⟩, ⟨(-1/2), 0⟩, strip299From0.certified 0 (by decide +kernel)⟩

def strip299Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(299/840), (5/14)⟩, ⟨(-3/4), (-1/2)⟩, strip299From0.certified 1 (by decide +kernel)⟩

def strip299Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(299/840), (5/14)⟩, ⟨(-1/2), 0⟩, strip299From0.certified 2 (by decide +kernel)⟩

def strip299Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(299/840), (5/14)⟩, ⟨(-1/2), 0⟩, strip299From0.certified 3 (by decide +kernel)⟩

def strip299Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(299/840), (5/14)⟩, ⟨0, (1/16)⟩, strip299From0.certified 4 (by decide +kernel)⟩

def strip299Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(299/840), (599/1680)⟩, ⟨(1/16), (1/8)⟩, strip299From0.certified 5 (by decide +kernel)⟩

def strip299Cell6 : CountRectangle :=
  ⟨6, 5, ⟨(599/1680), (5/14)⟩, ⟨(1/16), (1/8)⟩, strip299From0.certified 6 (by decide +kernel)⟩

def strip299Cell7 : CountRectangle :=
  ⟨7, 5, ⟨(299/840), (57/160)⟩, ⟨(1/8), (9/64)⟩, strip299From0.certified 7 (by decide +kernel)⟩

def strip299Cell8 : CountRectangle :=
  ⟨8, 5, ⟨(299/840), (2393/6720)⟩, ⟨(9/64), (5/32)⟩, strip299From0.certified 8 (by decide +kernel)⟩

def strip299Cell9 : CountRectangle :=
  ⟨9, 5, ⟨(2393/6720), (4787/13440)⟩, ⟨(9/64), (5/32)⟩, strip299From0.certified 9 (by decide +kernel)⟩

def strip299Cell10 : CountRectangle :=
  ⟨10, 5, ⟨(4787/13440), (57/160)⟩, ⟨(9/64), (5/32)⟩, strip299From0.certified 10 (by decide +kernel)⟩

def strip299Cell11 : CountRectangle :=
  ⟨11, 5, ⟨(57/160), (599/1680)⟩, ⟨(1/8), (9/64)⟩, strip299From0.certified 11 (by decide +kernel)⟩

def strip299Cell12 : CountRectangle :=
  ⟨12, 5, ⟨(57/160), (4789/13440)⟩, ⟨(9/64), (5/32)⟩, strip299From0.certified 12 (by decide +kernel)⟩

def strip299Cell13 : CountRectangle :=
  ⟨13, 5, ⟨(4789/13440), (479/1344)⟩, ⟨(9/64), (5/32)⟩, strip299From0.certified 13 (by decide +kernel)⟩

def strip299Cell14 : CountRectangle :=
  ⟨14, 5, ⟨(479/1344), (1597/4480)⟩, ⟨(9/64), (5/32)⟩, strip299From0.certified 14 (by decide +kernel)⟩

def strip299Cell15 : CountRectangle :=
  ⟨15, 5, ⟨(1597/4480), (599/1680)⟩, ⟨(9/64), (5/32)⟩, strip299From0.certified 15 (by decide +kernel)⟩

def strip299Cell16 : CountRectangle :=
  ⟨16, 6, ⟨(299/840), (57/160)⟩, ⟨(-27/32), (-13/16)⟩, strip299From16.certified 0 (by decide +kernel)⟩

def strip299Cell17 : CountRectangle :=
  ⟨17, 6, ⟨(57/160), (599/1680)⟩, ⟨(-27/32), (-13/16)⟩, strip299From16.certified 1 (by decide +kernel)⟩

def strip299Cell18 : CountRectangle :=
  ⟨18, 5, ⟨(599/1680), (1199/3360)⟩, ⟨(1/8), (9/64)⟩, strip299From16.certified 2 (by decide +kernel)⟩

def strip299Cell19 : CountRectangle :=
  ⟨19, 5, ⟨(599/1680), (4793/13440)⟩, ⟨(9/64), (5/32)⟩, strip299From16.certified 3 (by decide +kernel)⟩

def strip299Cell20 : CountRectangle :=
  ⟨20, 5, ⟨(4793/13440), (799/2240)⟩, ⟨(9/64), (5/32)⟩, strip299From16.certified 4 (by decide +kernel)⟩

def strip299Cell21 : CountRectangle :=
  ⟨21, 5, ⟨(799/2240), (137/384)⟩, ⟨(9/64), (5/32)⟩, strip299From16.certified 5 (by decide +kernel)⟩

def strip299Cell22 : CountRectangle :=
  ⟨22, 5, ⟨(137/384), (1199/3360)⟩, ⟨(9/64), (5/32)⟩, strip299From16.certified 6 (by decide +kernel)⟩

def strip299Cell23 : CountRectangle :=
  ⟨23, 5, ⟨(1199/3360), (5/14)⟩, ⟨(1/8), (9/64)⟩, strip299From16.certified 7 (by decide +kernel)⟩

def strip299Cell24 : CountRectangle :=
  ⟨24, 5, ⟨(1199/3360), (1599/4480)⟩, ⟨(9/64), (5/32)⟩, strip299From16.certified 8 (by decide +kernel)⟩

def strip299Cell25 : CountRectangle :=
  ⟨25, 5, ⟨(1599/4480), (2399/6720)⟩, ⟨(9/64), (5/32)⟩, strip299From16.certified 9 (by decide +kernel)⟩

def strip299Cell26 : CountRectangle :=
  ⟨26, 5, ⟨(2399/6720), (4799/13440)⟩, ⟨(9/64), (5/32)⟩, strip299From16.certified 10 (by decide +kernel)⟩

def strip299Cell27 : CountRectangle :=
  ⟨27, 5, ⟨(4799/13440), (5/14)⟩, ⟨(9/64), (5/32)⟩, strip299From16.certified 11 (by decide +kernel)⟩

def strip299Cell28 : CountRectangle :=
  ⟨28, 6, ⟨(599/1680), (1199/3360)⟩, ⟨(-27/32), (-13/16)⟩, strip299From16.certified 12 (by decide +kernel)⟩

def strip299Cell29 : CountRectangle :=
  ⟨29, 6, ⟨(1199/3360), (5/14)⟩, ⟨(-27/32), (-13/16)⟩, strip299From16.certified 13 (by decide +kernel)⟩

def strip299Cell30 : CountRectangle :=
  ⟨30, 6, ⟨(299/840), (5/14)⟩, ⟨(-13/16), (-3/4)⟩, strip299From16.certified 14 (by decide +kernel)⟩

def strip299Cell31 : CountRectangle :=
  ⟨31, 6, ⟨(299/840), (5/14)⟩, ⟨(-3/4), (-1/2)⟩, strip299From16.certified 15 (by decide +kernel)⟩

def strip299Cell32 : CountRectangle :=
  ⟨32, 6, ⟨(299/840), (5/14)⟩, ⟨(-1/2), 0⟩, strip299From32.certified 0 (by decide +kernel)⟩

def strip299Cell33 : CountRectangle :=
  ⟨33, 6, ⟨(299/840), (5/14)⟩, ⟨(-1/2), 0⟩, strip299From32.certified 1 (by decide +kernel)⟩

def strip299Box0 : CountCover :=
  ⟨⟨⟨(299/840), (5/14)⟩, ⟨(-75673/50000), (-76753/100000)⟩, (1263/10000), (91311/100000), (9903/25000), (59381/100000), (1263/10000), (10689/100000), (5643409657/5000000000), ⟨(4788008807/10000000000), (4878645681/10000000000)⟩, ⟨(-369181754618313/500000000000000), (-367494039963671/1000000000000000)⟩⟩,
   [⟨⟨(299/840), (5/14)⟩, [strip299Cell0]⟩]⟩

theorem strip299Box0_checked : strip299Box0.check 15 = true := by decide +kernel

def strip299Box1 : CountCover :=
  ⟨⟨⟨(299/840), (5/14)⟩, ⟨(-96967/50000), (-76753/100000)⟩, (1751/6250), (80367/100000), (7617/12500), (86517/100000), (1751/6250), (25009/100000), (12961/9600), ⟨(4788008807/10000000000), (4982661639/10000000000)⟩, ⟨(-483153751148913/500000000000000), (-367494039963671/1000000000000000)⟩⟩,
   [⟨⟨(299/840), (5/14)⟩, [strip299Cell1, strip299Cell2]⟩]⟩

theorem strip299Box1_checked : strip299Box1.check 15 = true := by decide +kernel

def strip299Box2 : CountCover :=
  ⟨⟨⟨(299/840), (5/14)⟩, ⟨(-38377/50000), (40427/100000)⟩, (15513/100000), (4467/5000), (10407/25000), (7743/12500), (15513/100000), (13043/100000), (5643409657/5000000000), ⟨(4788008807/10000000000), (1224576041/2500000000)⟩, ⟨(-46995554725457/125000000000000), (49505935609507/250000000000000)⟩⟩,
   [⟨⟨(299/840), (2393/6720)⟩, [strip299Cell3, strip299Cell4, strip299Cell5, strip299Cell7, strip299Cell8, strip299Cell16, strip299Cell30, strip299Cell31, strip299Cell32]⟩,
    ⟨⟨(2393/6720), (4787/13440)⟩, [strip299Cell3, strip299Cell4, strip299Cell5, strip299Cell7, strip299Cell9, strip299Cell16, strip299Cell30, strip299Cell31, strip299Cell32]⟩,
    ⟨⟨(4787/13440), (57/160)⟩, [strip299Cell3, strip299Cell4, strip299Cell5, strip299Cell7, strip299Cell10, strip299Cell16, strip299Cell30, strip299Cell31, strip299Cell32]⟩,
    ⟨⟨(57/160), (4789/13440)⟩, [strip299Cell3, strip299Cell4, strip299Cell5, strip299Cell11, strip299Cell12, strip299Cell17, strip299Cell30, strip299Cell31, strip299Cell32]⟩,
    ⟨⟨(4789/13440), (479/1344)⟩, [strip299Cell3, strip299Cell4, strip299Cell5, strip299Cell11, strip299Cell13, strip299Cell17, strip299Cell30, strip299Cell31, strip299Cell32]⟩,
    ⟨⟨(479/1344), (1597/4480)⟩, [strip299Cell3, strip299Cell4, strip299Cell5, strip299Cell11, strip299Cell14, strip299Cell17, strip299Cell30, strip299Cell31, strip299Cell32]⟩,
    ⟨⟨(1597/4480), (599/1680)⟩, [strip299Cell3, strip299Cell4, strip299Cell5, strip299Cell11, strip299Cell15, strip299Cell17, strip299Cell30, strip299Cell31, strip299Cell32]⟩,
    ⟨⟨(599/1680), (4793/13440)⟩, [strip299Cell3, strip299Cell4, strip299Cell6, strip299Cell18, strip299Cell19, strip299Cell28, strip299Cell30, strip299Cell31, strip299Cell32]⟩,
    ⟨⟨(4793/13440), (799/2240)⟩, [strip299Cell3, strip299Cell4, strip299Cell6, strip299Cell18, strip299Cell20, strip299Cell28, strip299Cell30, strip299Cell31, strip299Cell32]⟩,
    ⟨⟨(799/2240), (137/384)⟩, [strip299Cell3, strip299Cell4, strip299Cell6, strip299Cell18, strip299Cell21, strip299Cell28, strip299Cell30, strip299Cell31, strip299Cell32]⟩,
    ⟨⟨(137/384), (1199/3360)⟩, [strip299Cell3, strip299Cell4, strip299Cell6, strip299Cell18, strip299Cell22, strip299Cell28, strip299Cell30, strip299Cell31, strip299Cell32]⟩,
    ⟨⟨(1199/3360), (1599/4480)⟩, [strip299Cell3, strip299Cell4, strip299Cell6, strip299Cell23, strip299Cell24, strip299Cell29, strip299Cell30, strip299Cell31, strip299Cell32]⟩,
    ⟨⟨(1599/4480), (2399/6720)⟩, [strip299Cell3, strip299Cell4, strip299Cell6, strip299Cell23, strip299Cell25, strip299Cell29, strip299Cell30, strip299Cell31, strip299Cell32]⟩,
    ⟨⟨(2399/6720), (4799/13440)⟩, [strip299Cell3, strip299Cell4, strip299Cell6, strip299Cell23, strip299Cell26, strip299Cell29, strip299Cell30, strip299Cell31, strip299Cell32]⟩,
    ⟨⟨(4799/13440), (5/14)⟩, [strip299Cell3, strip299Cell4, strip299Cell6, strip299Cell23, strip299Cell27, strip299Cell29, strip299Cell30, strip299Cell31, strip299Cell32]⟩]⟩

theorem strip299Box2_checked : strip299Box2.check 15 = true := by decide +kernel

def strip299Box3 : CountCover :=
  ⟨⟨⟨(299/840), (5/14)⟩, ⟨(20213/50000), (107911/100000)⟩, (8713/100000), (93913/100000), (8867/25000), (13749/25000), (8713/100000), (747/10000), (5643409657/5000000000), ⟨(4788008807/10000000000), (4851808977/10000000000)⟩, ⟨(96780022015891/500000000000000), (523563558517047/1000000000000000)⟩⟩,
   [⟨⟨(299/840), (5/14)⟩, [strip299Cell33]⟩]⟩

theorem strip299Box3_checked : strip299Box3.check 15 = true := by decide +kernel

def strip299Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip299Box0, strip299Box0_checked⟩,
   ⟨strip299Box1, strip299Box1_checked⟩,
   ⟨strip299Box2, strip299Box2_checked⟩,
   ⟨strip299Box3, strip299Box3_checked⟩]

end Sharp.Step15.CountPlacement
