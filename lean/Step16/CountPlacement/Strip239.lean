module

public import Step16.Cover.Strip239

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip239Cell0 : CountRectangle :=
  ⟨0, 4, ⟨(239/840), (2/7)⟩, ⟨(-1/2), 0⟩, strip239From0.certified 0 (by decide +kernel)⟩

def strip239Cell1 : CountRectangle :=
  ⟨1, 4, ⟨(239/840), (2/7)⟩, ⟨0, (1/8)⟩, strip239From0.certified 1 (by decide +kernel)⟩

def strip239Cell2 : CountRectangle :=
  ⟨2, 4, ⟨(239/840), (2/7)⟩, ⟨(1/8), (3/16)⟩, strip239From0.certified 2 (by decide +kernel)⟩

def strip239Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(239/840), (2/7)⟩, ⟨(-13/16), (-3/4)⟩, strip239From0.certified 3 (by decide +kernel)⟩

def strip239Cell4 : CountRectangle :=
  ⟨4, 4, ⟨(239/840), (2/7)⟩, ⟨(-1/2), 0⟩, strip239From0.certified 4 (by decide +kernel)⟩

def strip239Cell5 : CountRectangle :=
  ⟨5, 4, ⟨(239/840), (2/7)⟩, ⟨0, (1/8)⟩, strip239From0.certified 5 (by decide +kernel)⟩

def strip239Cell6 : CountRectangle :=
  ⟨6, 4, ⟨(239/840), (479/1680)⟩, ⟨(1/8), (3/16)⟩, strip239From0.certified 6 (by decide +kernel)⟩

def strip239Cell7 : CountRectangle :=
  ⟨7, 4, ⟨(479/1680), (2/7)⟩, ⟨(1/8), (3/16)⟩, strip239From0.certified 7 (by decide +kernel)⟩

def strip239Cell8 : CountRectangle :=
  ⟨8, 5, ⟨(239/840), (479/1680)⟩, ⟨(-13/16), (-3/4)⟩, strip239From0.certified 8 (by decide +kernel)⟩

def strip239Cell9 : CountRectangle :=
  ⟨9, 5, ⟨(479/1680), (2/7)⟩, ⟨(-13/16), (-3/4)⟩, strip239From0.certified 9 (by decide +kernel)⟩

def strip239Cell10 : CountRectangle :=
  ⟨10, 4, ⟨(239/840), (2/7)⟩, ⟨0, (1/4)⟩, strip239From0.certified 10 (by decide +kernel)⟩

def strip239Cell11 : CountRectangle :=
  ⟨11, 4, ⟨(239/840), (2/7)⟩, ⟨(1/4), (1/2)⟩, strip239From0.certified 11 (by decide +kernel)⟩

def strip239Cell12 : CountRectangle :=
  ⟨12, 5, ⟨(239/840), (2/7)⟩, ⟨(-1/2), 0⟩, strip239From0.certified 12 (by decide +kernel)⟩

def strip239Cell13 : CountRectangle :=
  ⟨13, 4, ⟨(239/840), (7970602621204787/28000000000000000)⟩, ⟨(11/64), (3/16)⟩, strip239From0.certified 13 (by decide +kernel)⟩

def strip239Cell14 : CountRectangle :=
  ⟨14, 4, ⟨(7970602621204787/28000000000000000), (11961807863614361/42000000000000000)⟩, ⟨(11/64), (3/16)⟩, strip239From0.certified 14 (by decide +kernel)⟩

def strip239Cell15 : CountRectangle :=
  ⟨15, 4, ⟨(11961807863614361/42000000000000000), (23935423590843083/84000000000000000)⟩, ⟨(11/64), (3/16)⟩, strip239From0.certified 15 (by decide +kernel)⟩

def strip239Cell16 : CountRectangle :=
  ⟨16, 4, ⟨(23935423590843083/84000000000000000), (285086088743541/1000000000000000)⟩, ⟨(11/64), (3/16)⟩, strip239From16.certified 0 (by decide +kernel)⟩

def strip239Cell17 : CountRectangle :=
  ⟨17, 5, ⟨(239/840), (319/1120)⟩, ⟨(-13/16), (-51/64)⟩, strip239From16.certified 1 (by decide +kernel)⟩

def strip239Cell18 : CountRectangle :=
  ⟨18, 5, ⟨(239/840), (319/1120)⟩, ⟨(-51/64), (-25/32)⟩, strip239From16.certified 2 (by decide +kernel)⟩

def strip239Cell19 : CountRectangle :=
  ⟨19, 5, ⟨(319/1120), (479/1680)⟩, ⟨(-13/16), (-51/64)⟩, strip239From16.certified 3 (by decide +kernel)⟩

def strip239Cell20 : CountRectangle :=
  ⟨20, 5, ⟨(319/1120), (479/1680)⟩, ⟨(-51/64), (-25/32)⟩, strip239From16.certified 4 (by decide +kernel)⟩

def strip239Cell21 : CountRectangle :=
  ⟨21, 5, ⟨(239/840), (479/1680)⟩, ⟨(-25/32), (-3/4)⟩, strip239From16.certified 5 (by decide +kernel)⟩

def strip239Cell22 : CountRectangle :=
  ⟨22, 5, ⟨(479/1680), (137/480)⟩, ⟨(-13/16), (-51/64)⟩, strip239From16.certified 6 (by decide +kernel)⟩

def strip239Cell23 : CountRectangle :=
  ⟨23, 5, ⟨(479/1680), (137/480)⟩, ⟨(-51/64), (-25/32)⟩, strip239From16.certified 7 (by decide +kernel)⟩

def strip239Cell24 : CountRectangle :=
  ⟨24, 5, ⟨(137/480), (1919/6720)⟩, ⟨(-13/16), (-51/64)⟩, strip239From16.certified 8 (by decide +kernel)⟩

def strip239Cell25 : CountRectangle :=
  ⟨25, 5, ⟨(1919/6720), (2/7)⟩, ⟨(-13/16), (-51/64)⟩, strip239From16.certified 9 (by decide +kernel)⟩

def strip239Cell26 : CountRectangle :=
  ⟨26, 5, ⟨(137/480), (2/7)⟩, ⟨(-51/64), (-25/32)⟩, strip239From16.certified 10 (by decide +kernel)⟩

def strip239Cell27 : CountRectangle :=
  ⟨27, 5, ⟨(479/1680), (2/7)⟩, ⟨(-25/32), (-3/4)⟩, strip239From16.certified 11 (by decide +kernel)⟩

def strip239Cell28 : CountRectangle :=
  ⟨28, 5, ⟨(239/840), (2/7)⟩, ⟨(-3/4), (-1/2)⟩, strip239From16.certified 12 (by decide +kernel)⟩

def strip239Cell29 : CountRectangle :=
  ⟨29, 5, ⟨(239/840), (2/7)⟩, ⟨(-1/2), 0⟩, strip239From16.certified 13 (by decide +kernel)⟩

def strip239Cell30 : CountRectangle :=
  ⟨30, 5, ⟨(239/840), (479/1680)⟩, ⟨(-5/16), (-1/4)⟩, strip239From16.certified 14 (by decide +kernel)⟩

def strip239Cell31 : CountRectangle :=
  ⟨31, 5, ⟨(479/1680), (2/7)⟩, ⟨(-5/16), (-1/4)⟩, strip239From16.certified 15 (by decide +kernel)⟩

def strip239Cell32 : CountRectangle :=
  ⟨32, 5, ⟨(239/840), (2/7)⟩, ⟨(-1/4), 0⟩, strip239From32.certified 0 (by decide +kernel)⟩

def strip239Cell33 : CountRectangle :=
  ⟨33, 5, ⟨(239/840), (2/7)⟩, ⟨0, (1/2)⟩, strip239From32.certified 1 (by decide +kernel)⟩

def strip239Box0 : CountCover :=
  ⟨⟨⟨(239/840), (2/7)⟩, ⟨(-33639/20000), (-80313/100000)⟩, (16449/100000), (45353/50000), (5879/12500), (73637/100000), (16449/100000), (1351/12500), (71916342749949736286534413152586898985846440517185109853787/55380816814732470813839201553249114303581928543654937500000), ⟨(90237467/200000000), (1157481797/2500000000)⟩, ⟨(-38936530169283/50000000000000), (-7247241687171/20000000000000)⟩⟩,
   [⟨⟨(239/840), (2/7)⟩, [strip239Cell0, strip239Cell1, strip239Cell2, strip239Cell3]⟩]⟩

theorem strip239Box0_checked : strip239Box0.check 16 = true := by decide +kernel

def strip239Box1 : CountCover :=
  ⟨⟨⟨(239/840), (2/7)⟩, ⟨(-42409/25000), (-80313/100000)⟩, (769/4000), (17843/20000), (6171/12500), (75911/100000), (769/4000), (12089/100000), (1465851719305335669177570134359596778577195475712304433887/1135871441177689334012336310053476609038033299048062500000), ⟨(90237467/200000000), (290539139/625000000)⟩, ⟨(-12321474345851/15625000000000), (-7247241687171/20000000000000)⟩⟩,
   [⟨⟨(239/840), (479/1680)⟩, [strip239Cell4, strip239Cell5, strip239Cell6, strip239Cell8]⟩,
    ⟨⟨(479/1680), (2/7)⟩, [strip239Cell4, strip239Cell5, strip239Cell7, strip239Cell9]⟩]⟩

theorem strip239Box1_checked : strip239Box1.check 16 = true := by decide +kernel

def strip239Box2 : CountCover :=
  ⟨⟨⟨(239/840), (2/7)⟩, ⟨(-40157/50000), (17039/50000)⟩, (937/6250), (45737/50000), (43293/100000), (68437/100000), (937/6250), (4873/50000), (5533716796475778137081682917598145908684696679751939626711/4257171851958238323436872293627900187381920496664875000000), ⟨(90237467/200000000), (1155020651/2500000000)⟩, ⟨(-46382164282207/125000000000000), (19680396872389/125000000000000)⟩⟩,
   [⟨⟨(239/840), (2/7)⟩, [strip239Cell10, strip239Cell11, strip239Cell12]⟩]⟩

theorem strip239Box2_checked : strip239Box2.check 16 = true := by decide +kernel

def strip239Box3 : CountCover :=
  ⟨⟨⟨(239/840), (2/7)⟩, ⟨(-40157/50000), (17039/50000)⟩, (20203/100000), (44261/50000), (48133/100000), (7303/10000), (20203/100000), (3227/25000), (5345828562730276651738788685493040333985933631434341245107/4139817942083501467347348395660423879685437545637625000000), ⟨(90237467/200000000), (581899513/1250000000)⟩, ⟨(-23367338743541/62500000000000), (9914985802007/62500000000000)⟩⟩,
   [⟨⟨(239/840), (7970602621204787/28000000000000000)⟩, [strip239Cell13, strip239Cell17, strip239Cell18, strip239Cell21, strip239Cell28, strip239Cell29]⟩,
    ⟨⟨(7970602621204787/28000000000000000), (11961807863614361/42000000000000000)⟩, [strip239Cell14, strip239Cell17, strip239Cell18, strip239Cell21, strip239Cell28, strip239Cell29]⟩,
    ⟨⟨(11961807863614361/42000000000000000), (319/1120)⟩, [strip239Cell15, strip239Cell17, strip239Cell18, strip239Cell21, strip239Cell28, strip239Cell29]⟩,
    ⟨⟨(319/1120), (23935423590843083/84000000000000000)⟩, [strip239Cell15, strip239Cell19, strip239Cell20, strip239Cell21, strip239Cell28, strip239Cell29]⟩,
    ⟨⟨(23935423590843083/84000000000000000), (285086088743541/1000000000000000)⟩, [strip239Cell16, strip239Cell19, strip239Cell20, strip239Cell21, strip239Cell28, strip239Cell29]⟩,
    ⟨⟨(285086088743541/1000000000000000), (479/1680)⟩, [strip239Cell19, strip239Cell20, strip239Cell21, strip239Cell28, strip239Cell29]⟩,
    ⟨⟨(479/1680), (137/480)⟩, [strip239Cell22, strip239Cell23, strip239Cell27, strip239Cell28, strip239Cell29]⟩,
    ⟨⟨(137/480), (1919/6720)⟩, [strip239Cell24, strip239Cell26, strip239Cell27, strip239Cell28, strip239Cell29]⟩,
    ⟨⟨(1919/6720), (2/7)⟩, [strip239Cell25, strip239Cell26, strip239Cell27, strip239Cell28, strip239Cell29]⟩]⟩

theorem strip239Box3_checked : strip239Box3.check 16 = true := by decide +kernel

def strip239Box4 : CountCover :=
  ⟨⟨⟨(239/840), (2/7)⟩, ⟨(34077/100000), (37117/25000)⟩, (6463/25000), (42493/50000), (56383/100000), (83137/100000), (6463/25000), (3383/20000), (4268158803848113207395114733044922617372992267/3325651012989346808869780831105197703100000000), ⟨(90237467/200000000), (4692964231/10000000000)⟩, ⟨(3075022162959/20000000000000), (174188753362027/250000000000000)⟩⟩,
   [⟨⟨(239/840), (479/1680)⟩, [strip239Cell30, strip239Cell32, strip239Cell33]⟩,
    ⟨⟨(479/1680), (2/7)⟩, [strip239Cell31, strip239Cell32, strip239Cell33]⟩]⟩

theorem strip239Box4_checked : strip239Box4.check 16 = true := by decide +kernel

def strip239Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip239Box0, strip239Box0_checked⟩,
   ⟨strip239Box1, strip239Box1_checked⟩,
   ⟨strip239Box2, strip239Box2_checked⟩,
   ⟨strip239Box3, strip239Box3_checked⟩,
   ⟨strip239Box4, strip239Box4_checked⟩]

end Sharp.Step16.CountPlacement
