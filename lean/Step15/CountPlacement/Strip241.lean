module

public import Step15.Cover.Strip241

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip241Cell0 : CountRectangle :=
  ⟨0, 4, ⟨(241/840), (121/420)⟩, ⟨(-1/2), (-1/4)⟩, strip241From0.certified 0 (by decide +kernel)⟩

def strip241Cell1 : CountRectangle :=
  ⟨1, 4, ⟨(241/840), (121/420)⟩, ⟨(-1/4), 0⟩, strip241From0.certified 1 (by decide +kernel)⟩

def strip241Cell2 : CountRectangle :=
  ⟨2, 4, ⟨(241/840), (121/420)⟩, ⟨(-1/2), 0⟩, strip241From0.certified 2 (by decide +kernel)⟩

def strip241Cell3 : CountRectangle :=
  ⟨3, 4, ⟨(241/840), (4491500443883/15625000000000)⟩, ⟨(-3/4), (-1/2)⟩, strip241From0.certified 3 (by decide +kernel)⟩

def strip241Cell4 : CountRectangle :=
  ⟨4, 4, ⟨(241/840), (121/420)⟩, ⟨(-1/2), (-1/4)⟩, strip241From0.certified 4 (by decide +kernel)⟩

def strip241Cell5 : CountRectangle :=
  ⟨5, 4, ⟨(241/840), (121/420)⟩, ⟨(-1/4), 0⟩, strip241From0.certified 5 (by decide +kernel)⟩

def strip241Cell6 : CountRectangle :=
  ⟨6, 4, ⟨(241/840), (121/420)⟩, ⟨(-1/2), 0⟩, strip241From0.certified 6 (by decide +kernel)⟩

def strip241Cell7 : CountRectangle :=
  ⟨7, 4, ⟨(241/840), (121/420)⟩, ⟨0, (1/4)⟩, strip241From0.certified 7 (by decide +kernel)⟩

def strip241Cell8 : CountRectangle :=
  ⟨8, 4, ⟨(241/840), (121/420)⟩, ⟨(1/4), (1/2)⟩, strip241From0.certified 8 (by decide +kernel)⟩

def strip241Cell9 : CountRectangle :=
  ⟨9, 5, ⟨(54012914447683/187500000000000), (121/420)⟩, ⟨(-1/2), 0⟩, strip241From0.certified 9 (by decide +kernel)⟩

def strip241Cell10 : CountRectangle :=
  ⟨10, 4, ⟨(241/840), (121/420)⟩, ⟨(-1/2), 0⟩, strip241From0.certified 10 (by decide +kernel)⟩

def strip241Cell11 : CountRectangle :=
  ⟨11, 4, ⟨(241/840), (121/420)⟩, ⟨0, (1/8)⟩, strip241From0.certified 11 (by decide +kernel)⟩

def strip241Cell12 : CountRectangle :=
  ⟨12, 4, ⟨(241/840), (121/420)⟩, ⟨(1/8), (3/16)⟩, strip241From0.certified 12 (by decide +kernel)⟩

def strip241Cell13 : CountRectangle :=
  ⟨13, 5, ⟨(241/840), (121/420)⟩, ⟨(-13/16), (-3/4)⟩, strip241From0.certified 13 (by decide +kernel)⟩

def strip241Cell14 : CountRectangle :=
  ⟨14, 5, ⟨(241/840), (121/420)⟩, ⟨(-3/4), (-1/2)⟩, strip241From0.certified 14 (by decide +kernel)⟩

def strip241Cell15 : CountRectangle :=
  ⟨15, 5, ⟨(1080165455516609/3750000000000000), (121/420)⟩, ⟨(-1/2), 0⟩, strip241From0.certified 15 (by decide +kernel)⟩

def strip241Cell16 : CountRectangle :=
  ⟨16, 4, ⟨(241/840), (121/420)⟩, ⟨(-1/4), 0⟩, strip241From16.certified 0 (by decide +kernel)⟩

def strip241Cell17 : CountRectangle :=
  ⟨17, 4, ⟨(241/840), (121/420)⟩, ⟨0, (1/8)⟩, strip241From16.certified 1 (by decide +kernel)⟩

def strip241Cell18 : CountRectangle :=
  ⟨18, 4, ⟨(241/840), (23/80)⟩, ⟨(1/8), (3/16)⟩, strip241From16.certified 2 (by decide +kernel)⟩

def strip241Cell19 : CountRectangle :=
  ⟨19, 4, ⟨(23/80), (121/420)⟩, ⟨(1/8), (3/16)⟩, strip241From16.certified 3 (by decide +kernel)⟩

def strip241Cell20 : CountRectangle :=
  ⟨20, 5, ⟨(241/840), (23/80)⟩, ⟨(-13/16), (-3/4)⟩, strip241From16.certified 4 (by decide +kernel)⟩

def strip241Cell21 : CountRectangle :=
  ⟨21, 5, ⟨(23/80), (121/420)⟩, ⟨(-13/16), (-3/4)⟩, strip241From16.certified 5 (by decide +kernel)⟩

def strip241Cell22 : CountRectangle :=
  ⟨22, 5, ⟨(241/840), (121/420)⟩, ⟨(-3/4), (-1/2)⟩, strip241From16.certified 6 (by decide +kernel)⟩

def strip241Cell23 : CountRectangle :=
  ⟨23, 5, ⟨(13499167761253/46875000000000), (121/420)⟩, ⟨(-1/2), 0⟩, strip241From16.certified 7 (by decide +kernel)⟩

def strip241Cell24 : CountRectangle :=
  ⟨24, 5, ⟨(241/840), (121/420)⟩, ⟨(-9/16), (-1/2)⟩, strip241From16.certified 8 (by decide +kernel)⟩

def strip241Cell25 : CountRectangle :=
  ⟨25, 5, ⟨(241/840), (121/420)⟩, ⟨(-1/2), (-3/8)⟩, strip241From16.certified 9 (by decide +kernel)⟩

def strip241Cell26 : CountRectangle :=
  ⟨26, 5, ⟨(241/840), (121/420)⟩, ⟨(-3/8), (-5/16)⟩, strip241From16.certified 10 (by decide +kernel)⟩

def strip241Cell27 : CountRectangle :=
  ⟨27, 5, ⟨(241/840), (121/420)⟩, ⟨(-5/16), (-1/4)⟩, strip241From16.certified 11 (by decide +kernel)⟩

def strip241Cell28 : CountRectangle :=
  ⟨28, 5, ⟨(241/840), (23/80)⟩, ⟨(-1/4), (-3/16)⟩, strip241From16.certified 12 (by decide +kernel)⟩

def strip241Cell29 : CountRectangle :=
  ⟨29, 5, ⟨(23/80), (121/420)⟩, ⟨(-1/4), (-3/16)⟩, strip241From16.certified 13 (by decide +kernel)⟩

def strip241Cell30 : CountRectangle :=
  ⟨30, 5, ⟨(241/840), (23/80)⟩, ⟨(-3/16), (-1/8)⟩, strip241From16.certified 14 (by decide +kernel)⟩

def strip241Cell31 : CountRectangle :=
  ⟨31, 5, ⟨(23/80), (121/420)⟩, ⟨(-3/16), (-1/8)⟩, strip241From16.certified 15 (by decide +kernel)⟩

def strip241Cell32 : CountRectangle :=
  ⟨32, 5, ⟨(241/840), (121/420)⟩, ⟨(-1/8), 0⟩, strip241From32.certified 0 (by decide +kernel)⟩

def strip241Cell33 : CountRectangle :=
  ⟨33, 5, ⟨(241/840), (121/420)⟩, ⟨0, (1/2)⟩, strip241From32.certified 1 (by decide +kernel)⟩

def strip241Box0 : CountCover :=
  ⟨⟨⟨(241/840), (121/420)⟩, ⟨(-21411/12500), (-15931/20000)⟩, (4219/20000), (43503/50000), (53749/100000), (40717/50000), (4219/20000), (14359/100000), (506681476874305479694166760803237924136124438019177331530110321/393866418897924378114513163632290347151387559058997550000000000), ⟨(4523167247/10000000000), (2340724809/5000000000)⟩, ⟨(-50117258885499/62500000000000), (-72058577411957/200000000000000)⟩⟩,
   [⟨⟨(241/840), (121/420)⟩, [strip241Cell0, strip241Cell1]⟩]⟩

theorem strip241Box0_checked : strip241Box0.check 15 = true := by decide +kernel

def strip241Box1 : CountCover :=
  ⟨⟨⟨(241/840), (121/420)⟩, ⟨(-162951/100000), (-15931/20000)⟩, (18211/100000), (17791/20000), (4993/10000), (76669/100000), (18211/100000), (599/5000), (31859806842116633577332894068643382680241812660374848354039167/24746785299513493274553255061852646700779895574223850000000000), ⟨(4523167247/10000000000), (582608679/1250000000)⟩, ⟨(-94936666851729/125000000000000), (-72058577411957/200000000000000)⟩⟩,
   [⟨⟨(241/840), (121/420)⟩, [strip241Cell2]⟩]⟩

theorem strip241Box1_checked : strip241Box1.check 15 = true := by decide +kernel

def strip241Box2 : CountCover :=
  ⟨⟨⟨(241/840), (121/420)⟩, ⟨(-8663/5000), (-15931/20000)⟩, (21689/100000), (10917/12500), (11581/25000), (16069/20000), (21689/100000), (13529/100000), (42083/32000), ⟨(4523167247/10000000000), (292854823/625000000)⟩, ⟨(-2537001331649/3125000000000), (-72058577411957/200000000000000)⟩⟩,
   [⟨⟨(241/840), (4491500443883/15625000000000)⟩, [strip241Cell3, strip241Cell4, strip241Cell5]⟩,
    ⟨⟨(4491500443883/15625000000000), (121/420)⟩, [strip241Cell4, strip241Cell5]⟩]⟩

theorem strip241Box2_checked : strip241Box2.check 15 = true := by decide +kernel

def strip241Box3 : CountCover :=
  ⟨⟨⟨(241/840), (121/420)⟩, ⟨(-9957/12500), (9623/25000)⟩, (16617/100000), (44923/50000), (45073/100000), (70123/100000), (16617/100000), (437/4000), (1433943777693583861976797150479678740926432413122041243133959/1111340957160216755182162903291356875895109364045700000000000), ⟨(4523167247/10000000000), (232472779/500000000)⟩, ⟨(-2314731460503/6250000000000), (2237085552317/12500000000000)⟩⟩,
   [⟨⟨(241/840), (54012914447683/187500000000000)⟩, [strip241Cell6, strip241Cell7, strip241Cell8]⟩,
    ⟨⟨(54012914447683/187500000000000), (121/420)⟩, [strip241Cell6, strip241Cell7, strip241Cell8, strip241Cell9]⟩]⟩

theorem strip241Box3_checked : strip241Box3.check 15 = true := by decide +kernel

def strip241Box4 : CountCover :=
  ⟨⟨⟨(241/840), (121/420)⟩, ⟨(-9957/12500), (9623/25000)⟩, (4491/25000), (89081/100000), (24081/50000), (36453/50000), (4491/25000), (11709/100000), (370457367387696747558871856853468793230420723659604233344554901/287700582367288475055054834411783692246211372349050300000000000), ⟨(4523167247/10000000000), (4659102617/10000000000)⟩, ⟨(-46390684757469/125000000000000), (44834544483391/250000000000000)⟩⟩,
   [⟨⟨(241/840), (1080165455516609/3750000000000000)⟩, [strip241Cell10, strip241Cell11, strip241Cell12, strip241Cell13, strip241Cell14]⟩,
    ⟨⟨(1080165455516609/3750000000000000), (121/420)⟩, [strip241Cell10, strip241Cell11, strip241Cell12, strip241Cell13, strip241Cell14, strip241Cell15]⟩]⟩

theorem strip241Box4_checked : strip241Box4.check 15 = true := by decide +kernel

def strip241Box5 : CountCover :=
  ⟨⟨⟨(241/840), (121/420)⟩, ⟨(-9957/12500), (9623/25000)⟩, (21343/100000), (87313/100000), (4253/10000), (37323/50000), (21343/100000), (3387/25000), (42083/32000), ⟨(4523167247/10000000000), (58540189/125000000)⟩, ⟨(-582884661873/1562500000000), (563332238747/3125000000000)⟩⟩,
   [⟨⟨(241/840), (23/80)⟩, [strip241Cell16, strip241Cell17, strip241Cell18, strip241Cell20, strip241Cell22]⟩,
    ⟨⟨(23/80), (13499167761253/46875000000000)⟩, [strip241Cell16, strip241Cell17, strip241Cell19, strip241Cell21, strip241Cell22]⟩,
    ⟨⟨(13499167761253/46875000000000), (121/420)⟩, [strip241Cell16, strip241Cell17, strip241Cell19, strip241Cell21, strip241Cell22, strip241Cell23]⟩]⟩

theorem strip241Box5_checked : strip241Box5.check 15 = true := by decide +kernel

def strip241Box6 : CountCover :=
  ⟨⟨⟨(241/840), (121/420)⟩, ⟨(38491/100000), (156639/100000)⟩, (28973/100000), (81593/100000), (15249/25000), (88797/100000), (28973/100000), (967/5000), (12585139315571345563855707985509630948490505338477/9912772223959675622442199076415843186225000000000), ⟨(4523167247/10000000000), (236860563/500000000)⟩, ⟨(174101230504277/1000000000000000), (37101601727757/50000000000000)⟩⟩,
   [⟨⟨(241/840), (23/80)⟩, [strip241Cell24, strip241Cell25, strip241Cell26, strip241Cell27, strip241Cell28, strip241Cell30, strip241Cell32, strip241Cell33]⟩,
    ⟨⟨(23/80), (121/420)⟩, [strip241Cell24, strip241Cell25, strip241Cell26, strip241Cell27, strip241Cell29, strip241Cell31, strip241Cell32, strip241Cell33]⟩]⟩

theorem strip241Box6_checked : strip241Box6.check 15 = true := by decide +kernel

def strip241Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip241Box0, strip241Box0_checked⟩,
   ⟨strip241Box1, strip241Box1_checked⟩,
   ⟨strip241Box2, strip241Box2_checked⟩,
   ⟨strip241Box3, strip241Box3_checked⟩,
   ⟨strip241Box4, strip241Box4_checked⟩,
   ⟨strip241Box5, strip241Box5_checked⟩,
   ⟨strip241Box6, strip241Box6_checked⟩]

end Sharp.Step15.CountPlacement
