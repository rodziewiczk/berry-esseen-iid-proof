module

public import Step15.Cover.Strip261

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip261Cell0 : CountRectangle :=
  ⟨0, 4, ⟨(87/280), (131/420)⟩, ⟨(-1/2), 0⟩, strip261From0.certified 0 (by decide +kernel)⟩

def strip261Cell1 : CountRectangle :=
  ⟨1, 4, ⟨(87/280), (131/420)⟩, ⟨0, (1/16)⟩, strip261From0.certified 1 (by decide +kernel)⟩

def strip261Cell2 : CountRectangle :=
  ⟨2, 4, ⟨(87/280), (523/1680)⟩, ⟨(1/16), (1/8)⟩, strip261From0.certified 2 (by decide +kernel)⟩

def strip261Cell3 : CountRectangle :=
  ⟨3, 4, ⟨(523/1680), (131/420)⟩, ⟨(1/16), (1/8)⟩, strip261From0.certified 3 (by decide +kernel)⟩

def strip261Cell4 : CountRectangle :=
  ⟨4, 4, ⟨(87/280), (523/1680)⟩, ⟨(1/8), (3/16)⟩, strip261From0.certified 4 (by decide +kernel)⟩

def strip261Cell5 : CountRectangle :=
  ⟨5, 4, ⟨(523/1680), (131/420)⟩, ⟨(1/8), (3/16)⟩, strip261From0.certified 5 (by decide +kernel)⟩

def strip261Cell6 : CountRectangle :=
  ⟨6, 5, ⟨(87/280), (131/420)⟩, ⟨(-13/16), (-3/4)⟩, strip261From0.certified 6 (by decide +kernel)⟩

def strip261Cell7 : CountRectangle :=
  ⟨7, 5, ⟨(87/280), (131/420)⟩, ⟨(-3/4), (-1/2)⟩, strip261From0.certified 7 (by decide +kernel)⟩

def strip261Cell8 : CountRectangle :=
  ⟨8, 4, ⟨(87/280), (131/420)⟩, ⟨(-1/2), 0⟩, strip261From0.certified 8 (by decide +kernel)⟩

def strip261Cell9 : CountRectangle :=
  ⟨9, 4, ⟨(87/280), (131/420)⟩, ⟨0, (1/16)⟩, strip261From0.certified 9 (by decide +kernel)⟩

def strip261Cell10 : CountRectangle :=
  ⟨10, 4, ⟨(87/280), (523/1680)⟩, ⟨(1/16), (1/8)⟩, strip261From0.certified 10 (by decide +kernel)⟩

def strip261Cell11 : CountRectangle :=
  ⟨11, 4, ⟨(523/1680), (131/420)⟩, ⟨(1/16), (1/8)⟩, strip261From0.certified 11 (by decide +kernel)⟩

def strip261Cell12 : CountRectangle :=
  ⟨12, 4, ⟨(87/280), (523/1680)⟩, ⟨(1/8), (3/16)⟩, strip261From0.certified 12 (by decide +kernel)⟩

def strip261Cell13 : CountRectangle :=
  ⟨13, 4, ⟨(523/1680), (131/420)⟩, ⟨(1/8), (3/16)⟩, strip261From0.certified 13 (by decide +kernel)⟩

def strip261Cell14 : CountRectangle :=
  ⟨14, 5, ⟨(87/280), (131/420)⟩, ⟨(-13/16), (-3/4)⟩, strip261From0.certified 14 (by decide +kernel)⟩

def strip261Cell15 : CountRectangle :=
  ⟨15, 5, ⟨(87/280), (131/420)⟩, ⟨(-3/4), (-1/2)⟩, strip261From0.certified 15 (by decide +kernel)⟩

def strip261Cell16 : CountRectangle :=
  ⟨16, 4, ⟨(87/280), (131/420)⟩, ⟨(-1/2), 0⟩, strip261From16.certified 0 (by decide +kernel)⟩

def strip261Cell17 : CountRectangle :=
  ⟨17, 4, ⟨(87/280), (131/420)⟩, ⟨0, (1/4)⟩, strip261From16.certified 1 (by decide +kernel)⟩

def strip261Cell18 : CountRectangle :=
  ⟨18, 4, ⟨(87/280), (131/420)⟩, ⟨(1/4), (1/2)⟩, strip261From16.certified 2 (by decide +kernel)⟩

def strip261Cell19 : CountRectangle :=
  ⟨19, 5, ⟨(87/280), (131/420)⟩, ⟨(-3/4), (-5/8)⟩, strip261From16.certified 3 (by decide +kernel)⟩

def strip261Cell20 : CountRectangle :=
  ⟨20, 5, ⟨(87/280), (131/420)⟩, ⟨(-5/8), (-1/2)⟩, strip261From16.certified 4 (by decide +kernel)⟩

def strip261Cell21 : CountRectangle :=
  ⟨21, 5, ⟨(87/280), (131/420)⟩, ⟨(-1/2), (-1/4)⟩, strip261From16.certified 5 (by decide +kernel)⟩

def strip261Cell22 : CountRectangle :=
  ⟨22, 5, ⟨(87/280), (131/420)⟩, ⟨(-1/4), 0⟩, strip261From16.certified 6 (by decide +kernel)⟩

def strip261Cell23 : CountRectangle :=
  ⟨23, 5, ⟨(87/280), (523/1680)⟩, ⟨(-23/32), (-11/16)⟩, strip261From16.certified 7 (by decide +kernel)⟩

def strip261Cell24 : CountRectangle :=
  ⟨24, 5, ⟨(523/1680), (131/420)⟩, ⟨(-23/32), (-11/16)⟩, strip261From16.certified 8 (by decide +kernel)⟩

def strip261Cell25 : CountRectangle :=
  ⟨25, 5, ⟨(87/280), (131/420)⟩, ⟨(-11/16), (-5/8)⟩, strip261From16.certified 9 (by decide +kernel)⟩

def strip261Cell26 : CountRectangle :=
  ⟨26, 5, ⟨(87/280), (131/420)⟩, ⟨(-5/8), (-1/2)⟩, strip261From16.certified 10 (by decide +kernel)⟩

def strip261Cell27 : CountRectangle :=
  ⟨27, 5, ⟨(87/280), (131/420)⟩, ⟨(-1/2), (-3/8)⟩, strip261From16.certified 11 (by decide +kernel)⟩

def strip261Cell28 : CountRectangle :=
  ⟨28, 5, ⟨(87/280), (131/420)⟩, ⟨(-3/8), (-5/16)⟩, strip261From16.certified 12 (by decide +kernel)⟩

def strip261Cell29 : CountRectangle :=
  ⟨29, 5, ⟨(87/280), (523/1680)⟩, ⟨(-5/16), (-1/4)⟩, strip261From16.certified 13 (by decide +kernel)⟩

def strip261Cell30 : CountRectangle :=
  ⟨30, 5, ⟨(523/1680), (131/420)⟩, ⟨(-5/16), (-1/4)⟩, strip261From16.certified 14 (by decide +kernel)⟩

def strip261Cell31 : CountRectangle :=
  ⟨31, 5, ⟨(87/280), (131/420)⟩, ⟨(-1/4), 0⟩, strip261From16.certified 15 (by decide +kernel)⟩

def strip261Cell32 : CountRectangle :=
  ⟨32, 5, ⟨(87/280), (131/420)⟩, ⟨(-1/4), 0⟩, strip261From32.certified 0 (by decide +kernel)⟩

def strip261Cell33 : CountRectangle :=
  ⟨33, 5, ⟨(87/280), (131/420)⟩, ⟨0, (1/4)⟩, strip261From32.certified 1 (by decide +kernel)⟩

def strip261Cell34 : CountRectangle :=
  ⟨34, 6, ⟨(87/280), (131/420)⟩, ⟨(-3/4), (-1/2)⟩, strip261From32.certified 2 (by decide +kernel)⟩

def strip261Box0 : CountCover :=
  ⟨⟨⟨(87/280), (131/420)⟩, ⟨(-82479/50000), (-3111/4000)⟩, (1087/6250), (88963/100000), (11777/25000), (36191/50000), (1087/6250), (3201/25000), (138359369316345691030454817798248649166254718515029655018957/112414787511408695505665441076834730822968291858050000000000), ⟨(925572079/2000000000), (38049639/80000000)⟩, ⟨(-3138296175081/4000000000000), (-2879454737769/8000000000000)⟩⟩,
   [⟨⟨(87/280), (523/1680)⟩, [strip261Cell0, strip261Cell1, strip261Cell2, strip261Cell4, strip261Cell6, strip261Cell7]⟩,
    ⟨⟨(523/1680), (131/420)⟩, [strip261Cell0, strip261Cell1, strip261Cell3, strip261Cell5, strip261Cell6, strip261Cell7]⟩]⟩

theorem strip261Box0_checked : strip261Box0.check 15 = true := by decide +kernel

def strip261Box1 : CountCover :=
  ⟨⟨⟨(87/280), (131/420)⟩, ⟨(-79531/50000), (-3111/4000)⟩, (4097/25000), (22423/25000), (9103/20000), (70449/100000), (4097/25000), (2311/20000), (4635572016358200421632196939966957893142346456472291871810399/3777240462787043547363840224520629350961595273352443750000000), ⟨(925572079/2000000000), (118729081/250000000)⟩, ⟨(-9442642541011/12500000000000), (-2879454737769/8000000000000)⟩⟩,
   [⟨⟨(87/280), (523/1680)⟩, [strip261Cell8, strip261Cell9, strip261Cell10, strip261Cell12, strip261Cell14, strip261Cell15]⟩,
    ⟨⟨(523/1680), (131/420)⟩, [strip261Cell8, strip261Cell9, strip261Cell11, strip261Cell13, strip261Cell14, strip261Cell15]⟩]⟩

theorem strip261Box1_checked : strip261Box1.check 15 = true := by decide +kernel

def strip261Box2 : CountCover :=
  ⟨⟨⟨(87/280), (131/420)⟩, ⟨(-6603/4000), (-3111/4000)⟩, (3247/20000), (89753/100000), (9153/20000), (35423/50000), (3247/20000), (11819/100000), (12961/9600), ⟨(925572079/2000000000), (949617849/2000000000)⟩, ⟨(-6270326656947/8000000000000), (-2879454737769/8000000000000)⟩⟩,
   [⟨⟨(87/280), (131/420)⟩, [strip261Cell16, strip261Cell17, strip261Cell18]⟩]⟩

theorem strip261Box2_checked : strip261Box2.check 15 = true := by decide +kernel

def strip261Box3 : CountCover :=
  ⟨⟨⟨(87/280), (131/420)⟩, ⟨(-4861/6250), (7949/20000)⟩, (20721/100000), (43339/50000), (24943/50000), (18679/25000), (20721/100000), (15509/100000), (4866380678406372216290803525015653575350307993974786223/3955803286022116798898122588059405987499970507812500000), ⟨(925572079/2000000000), (4779478857/10000000000)⟩, ⟨(-23233046723877/62500000000000), (37992077434293/200000000000000)⟩⟩,
   [⟨⟨(87/280), (131/420)⟩, [strip261Cell19, strip261Cell20, strip261Cell21, strip261Cell22]⟩]⟩

theorem strip261Box3_checked : strip261Box3.check 15 = true := by decide +kernel

def strip261Box4 : CountCover :=
  ⟨⟨⟨(87/280), (131/420)⟩, ⟨(-4861/6250), (7949/20000)⟩, (5907/25000), (84853/100000), (10449/20000), (38543/50000), (5907/25000), (16961/100000), (158027739082738585948808362848102734259403096675712975583834117484925753/129269673700940337870370779938073250175323001962391335330088325000000000), ⟨(925572079/2000000000), (959942043/2000000000)⟩, ⟨(-4666278271023/12500000000000), (7630579299807/40000000000000)⟩⟩,
   [⟨⟨(87/280), (523/1680)⟩, [strip261Cell23, strip261Cell25, strip261Cell26, strip261Cell27, strip261Cell28, strip261Cell29, strip261Cell31]⟩,
    ⟨⟨(523/1680), (131/420)⟩, [strip261Cell24, strip261Cell25, strip261Cell26, strip261Cell27, strip261Cell28, strip261Cell30, strip261Cell31]⟩]⟩

theorem strip261Box4_checked : strip261Box4.check 15 = true := by decide +kernel

def strip261Box5 : CountCover :=
  ⟨⟨⟨(87/280), (131/420)⟩, ⟨(1242/3125), (31453/20000)⟩, (22629/100000), (85483/100000), (5219/10000), (77981/100000), (22629/100000), (16283/100000), (27502278859459010096974429155976489895962214621868564956531809990835033/22488936897267741808874801958253368529518975467800174619756934375000000), ⟨(925572079/2000000000), (2396383637/5000000000)⟩, ⟨(574780261059/3125000000000), (75373454534561/100000000000000)⟩⟩,
   [⟨⟨(87/280), (131/420)⟩, [strip261Cell32, strip261Cell33, strip261Cell34]⟩]⟩

theorem strip261Box5_checked : strip261Box5.check 15 = true := by decide +kernel

def strip261Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip261Box0, strip261Box0_checked⟩,
   ⟨strip261Box1, strip261Box1_checked⟩,
   ⟨strip261Box2, strip261Box2_checked⟩,
   ⟨strip261Box3, strip261Box3_checked⟩,
   ⟨strip261Box4, strip261Box4_checked⟩,
   ⟨strip261Box5, strip261Box5_checked⟩]

end Sharp.Step15.CountPlacement
