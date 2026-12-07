module

public import Step16.Cover.Strip230

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip230Cell0 : CountRectangle :=
  ⟨0, 4, ⟨(23/84), (11/40)⟩, ⟨(-1/2), (-3/8)⟩, strip230From0.certified 0 (by decide +kernel)⟩

def strip230Cell1 : CountRectangle :=
  ⟨1, 4, ⟨(23/84), (11/40)⟩, ⟨(-3/8), (-5/16)⟩, strip230From0.certified 1 (by decide +kernel)⟩

def strip230Cell2 : CountRectangle :=
  ⟨2, 4, ⟨(23/84), (11/40)⟩, ⟨(-5/16), (-1/4)⟩, strip230From0.certified 2 (by decide +kernel)⟩

def strip230Cell3 : CountRectangle :=
  ⟨3, 4, ⟨(23/84), (11/40)⟩, ⟨(-1/4), 0⟩, strip230From0.certified 3 (by decide +kernel)⟩

def strip230Cell4 : CountRectangle :=
  ⟨4, 4, ⟨(23/84), (11/40)⟩, ⟨0, (1/16)⟩, strip230From0.certified 4 (by decide +kernel)⟩

def strip230Cell5 : CountRectangle :=
  ⟨5, 4, ⟨(23/84), (11/40)⟩, ⟨0, (1/4)⟩, strip230From0.certified 5 (by decide +kernel)⟩

def strip230Cell6 : CountRectangle :=
  ⟨6, 4, ⟨(23/84), (11/40)⟩, ⟨(1/4), (1/2)⟩, strip230From0.certified 6 (by decide +kernel)⟩

def strip230Cell7 : CountRectangle :=
  ⟨7, 5, ⟨(23/84), (11/40)⟩, ⟨(-1/2), 0⟩, strip230From0.certified 7 (by decide +kernel)⟩

def strip230Cell8 : CountRectangle :=
  ⟨8, 4, ⟨(23/84), (11/40)⟩, ⟨0, (1/8)⟩, strip230From0.certified 8 (by decide +kernel)⟩

def strip230Cell9 : CountRectangle :=
  ⟨9, 4, ⟨(23/84), (461/1680)⟩, ⟨(1/8), (5/32)⟩, strip230From0.certified 9 (by decide +kernel)⟩

def strip230Cell10 : CountRectangle :=
  ⟨10, 4, ⟨(23/84), (307/1120)⟩, ⟨(5/32), (3/16)⟩, strip230From0.certified 10 (by decide +kernel)⟩

def strip230Cell11 : CountRectangle :=
  ⟨11, 4, ⟨(307/1120), (461/1680)⟩, ⟨(5/32), (3/16)⟩, strip230From0.certified 11 (by decide +kernel)⟩

def strip230Cell12 : CountRectangle :=
  ⟨12, 4, ⟨(461/1680), (11/40)⟩, ⟨(1/8), (5/32)⟩, strip230From0.certified 12 (by decide +kernel)⟩

def strip230Cell13 : CountRectangle :=
  ⟨13, 4, ⟨(461/1680), (923/3360)⟩, ⟨(5/32), (3/16)⟩, strip230From0.certified 13 (by decide +kernel)⟩

def strip230Cell14 : CountRectangle :=
  ⟨14, 4, ⟨(923/3360), (11/40)⟩, ⟨(5/32), (3/16)⟩, strip230From0.certified 14 (by decide +kernel)⟩

def strip230Cell15 : CountRectangle :=
  ⟨15, 5, ⟨(23/84), (307/1120)⟩, ⟨(-13/16), (-25/32)⟩, strip230From0.certified 15 (by decide +kernel)⟩

def strip230Cell16 : CountRectangle :=
  ⟨16, 5, ⟨(307/1120), (461/1680)⟩, ⟨(-13/16), (-25/32)⟩, strip230From16.certified 0 (by decide +kernel)⟩

def strip230Cell17 : CountRectangle :=
  ⟨17, 5, ⟨(23/84), (461/1680)⟩, ⟨(-25/32), (-3/4)⟩, strip230From16.certified 1 (by decide +kernel)⟩

def strip230Cell18 : CountRectangle :=
  ⟨18, 5, ⟨(461/1680), (923/3360)⟩, ⟨(-13/16), (-25/32)⟩, strip230From16.certified 2 (by decide +kernel)⟩

def strip230Cell19 : CountRectangle :=
  ⟨19, 5, ⟨(923/3360), (11/40)⟩, ⟨(-13/16), (-51/64)⟩, strip230From16.certified 3 (by decide +kernel)⟩

def strip230Cell20 : CountRectangle :=
  ⟨20, 5, ⟨(923/3360), (11/40)⟩, ⟨(-51/64), (-25/32)⟩, strip230From16.certified 4 (by decide +kernel)⟩

def strip230Cell21 : CountRectangle :=
  ⟨21, 5, ⟨(461/1680), (11/40)⟩, ⟨(-25/32), (-3/4)⟩, strip230From16.certified 5 (by decide +kernel)⟩

def strip230Cell22 : CountRectangle :=
  ⟨22, 5, ⟨(23/84), (11/40)⟩, ⟨(-3/4), (-1/2)⟩, strip230From16.certified 6 (by decide +kernel)⟩

def strip230Cell23 : CountRectangle :=
  ⟨23, 5, ⟨(23/84), (11/40)⟩, ⟨(-1/2), 0⟩, strip230From16.certified 7 (by decide +kernel)⟩

def strip230Cell24 : CountRectangle :=
  ⟨24, 5, ⟨(23/84), (11/40)⟩, ⟨(-1/2), (-1/4)⟩, strip230From16.certified 8 (by decide +kernel)⟩

def strip230Cell25 : CountRectangle :=
  ⟨25, 5, ⟨(23/84), (11/40)⟩, ⟨(-1/4), 0⟩, strip230From16.certified 9 (by decide +kernel)⟩

def strip230Cell26 : CountRectangle :=
  ⟨26, 5, ⟨(23/84), (11/40)⟩, ⟨0, (1/2)⟩, strip230From16.certified 10 (by decide +kernel)⟩

def strip230Box0 : CountCover :=
  ⟨⟨⟨(23/84), (11/40)⟩, ⟨(-34473/20000), (-80313/100000)⟩, (24237/100000), (10793/12500), (56363/100000), (8383/10000), (24237/100000), (14993/100000), (39080565263234760368683743301421187104243498701/29744564344020331508377949329236934500000000000), ⟨(1114781/2500000), (2315832059/5000000000)⟩, ⟨(-79833678569907/100000000000000), (-89531406453/250000000000)⟩⟩,
   [⟨⟨(23/84), (11/40)⟩, [strip230Cell0, strip230Cell1, strip230Cell2, strip230Cell3, strip230Cell4]⟩]⟩

theorem strip230Box0_checked : strip230Box0.check 16 = true := by decide +kernel

def strip230Box1 : CountCover :=
  ⟨⟨⟨(23/84), (11/40)⟩, ⟨(-40157/50000), (17039/50000)⟩, (15259/100000), (45711/50000), (41883/100000), (8351/12500), (15259/100000), (294/3125), (327193249321103511224916635083460021169543161569307515220239/245820800836318446522350390267402576939814388240800000000000), ⟨(1114781/2500000), (4570687859/10000000000)⟩, ⟨(-183545112353863/500000000000000), (77879950429501/500000000000000)⟩⟩,
   [⟨⟨(23/84), (11/40)⟩, [strip230Cell5, strip230Cell6, strip230Cell7]⟩]⟩

theorem strip230Box1_checked : strip230Box1.check 16 = true := by decide +kernel

def strip230Box2 : CountCover :=
  ⟨⟨⟨(23/84), (11/40)⟩, ⟨(-40157/50000), (17039/50000)⟩, (20891/100000), (2761/3125), (49593/100000), (9333/12500), (20891/100000), (6367/50000), (1667942911127823460607789825337999459403115209712244767052081/1263317538298951156732340119725125725911961921487200000000000), ⟨(1114781/2500000), (4609033251/10000000000)⟩, ⟨(-185084948260407/500000000000000), (78533317563789/500000000000000)⟩⟩,
   [⟨⟨(23/84), (307/1120)⟩, [strip230Cell8, strip230Cell9, strip230Cell10, strip230Cell15, strip230Cell17, strip230Cell22, strip230Cell23]⟩,
    ⟨⟨(307/1120), (461/1680)⟩, [strip230Cell8, strip230Cell9, strip230Cell11, strip230Cell16, strip230Cell17, strip230Cell22, strip230Cell23]⟩,
    ⟨⟨(461/1680), (923/3360)⟩, [strip230Cell8, strip230Cell12, strip230Cell13, strip230Cell18, strip230Cell21, strip230Cell22, strip230Cell23]⟩,
    ⟨⟨(923/3360), (11/40)⟩, [strip230Cell8, strip230Cell12, strip230Cell14, strip230Cell19, strip230Cell20, strip230Cell21, strip230Cell22, strip230Cell23]⟩]⟩

theorem strip230Box2_checked : strip230Box2.check 16 = true := by decide +kernel

def strip230Box3 : CountCover :=
  ⟨⟨⟨(23/84), (11/40)⟩, ⟨(34077/100000), (37117/25000)⟩, (5261/20000), (10623/12500), (1826/3125), (42791/50000), (5261/20000), (8237/50000), (890392269092678817779255349585331745519841554563/679151333847737933499725673424160965500000000000), ⟨(1114781/2500000), (4645596033/10000000000)⟩, ⟨(37988392137/250000000000), (172430587956861/250000000000000)⟩⟩,
   [⟨⟨(23/84), (11/40)⟩, [strip230Cell24, strip230Cell25, strip230Cell26]⟩]⟩

theorem strip230Box3_checked : strip230Box3.check 16 = true := by decide +kernel

def strip230Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip230Box0, strip230Box0_checked⟩,
   ⟨strip230Box1, strip230Box1_checked⟩,
   ⟨strip230Box2, strip230Box2_checked⟩,
   ⟨strip230Box3, strip230Box3_checked⟩]

end Sharp.Step16.CountPlacement
