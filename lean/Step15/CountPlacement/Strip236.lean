module

public import Step15.Cover.Strip236

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip236Cell0 : CountRectangle :=
  ⟨0, 4, ⟨(59/210), (79/280)⟩, ⟨(-3/4), (-1/2)⟩, strip236From0.certified 0 (by decide +kernel)⟩

def strip236Cell1 : CountRectangle :=
  ⟨1, 4, ⟨(59/210), (79/280)⟩, ⟨(-1/2), (-3/8)⟩, strip236From0.certified 1 (by decide +kernel)⟩

def strip236Cell2 : CountRectangle :=
  ⟨2, 4, ⟨(59/210), (79/280)⟩, ⟨(-3/8), (-1/4)⟩, strip236From0.certified 2 (by decide +kernel)⟩

def strip236Cell3 : CountRectangle :=
  ⟨3, 4, ⟨(59/210), (79/280)⟩, ⟨(-1/4), 0⟩, strip236From0.certified 3 (by decide +kernel)⟩

def strip236Cell4 : CountRectangle :=
  ⟨4, 4, ⟨(59/210), (79/280)⟩, ⟨(-3/4), (-1/2)⟩, strip236From0.certified 4 (by decide +kernel)⟩

def strip236Cell5 : CountRectangle :=
  ⟨5, 4, ⟨(59/210), (79/280)⟩, ⟨(-1/2), (-1/4)⟩, strip236From0.certified 5 (by decide +kernel)⟩

def strip236Cell6 : CountRectangle :=
  ⟨6, 4, ⟨(59/210), (79/280)⟩, ⟨(-1/4), 0⟩, strip236From0.certified 6 (by decide +kernel)⟩

def strip236Cell7 : CountRectangle :=
  ⟨7, 4, ⟨(59/210), (79/280)⟩, ⟨(-1/2), 0⟩, strip236From0.certified 7 (by decide +kernel)⟩

def strip236Cell8 : CountRectangle :=
  ⟨8, 4, ⟨(59/210), (79/280)⟩, ⟨0, (1/4)⟩, strip236From0.certified 8 (by decide +kernel)⟩

def strip236Cell9 : CountRectangle :=
  ⟨9, 4, ⟨(59/210), (79/280)⟩, ⟨(1/4), (1/2)⟩, strip236From0.certified 9 (by decide +kernel)⟩

def strip236Cell10 : CountRectangle :=
  ⟨10, 4, ⟨(59/210), (79/280)⟩, ⟨(-1/4), 0⟩, strip236From0.certified 10 (by decide +kernel)⟩

def strip236Cell11 : CountRectangle :=
  ⟨11, 4, ⟨(59/210), (79/280)⟩, ⟨0, (1/8)⟩, strip236From0.certified 11 (by decide +kernel)⟩

def strip236Cell12 : CountRectangle :=
  ⟨12, 4, ⟨(59/210), (473/1680)⟩, ⟨(1/8), (3/16)⟩, strip236From0.certified 12 (by decide +kernel)⟩

def strip236Cell13 : CountRectangle :=
  ⟨13, 4, ⟨(473/1680), (79/280)⟩, ⟨(1/8), (3/16)⟩, strip236From0.certified 13 (by decide +kernel)⟩

def strip236Cell14 : CountRectangle :=
  ⟨14, 5, ⟨(59/210), (473/1680)⟩, ⟨(-13/16), (-3/4)⟩, strip236From0.certified 14 (by decide +kernel)⟩

def strip236Cell15 : CountRectangle :=
  ⟨15, 5, ⟨(473/1680), (79/280)⟩, ⟨(-13/16), (-3/4)⟩, strip236From0.certified 15 (by decide +kernel)⟩

def strip236Cell16 : CountRectangle :=
  ⟨16, 5, ⟨(59/210), (79/280)⟩, ⟨(-3/4), (-1/2)⟩, strip236From16.certified 0 (by decide +kernel)⟩

def strip236Cell17 : CountRectangle :=
  ⟨17, 4, ⟨(59/210), (79/280)⟩, ⟨(-1/4), 0⟩, strip236From16.certified 1 (by decide +kernel)⟩

def strip236Cell18 : CountRectangle :=
  ⟨18, 4, ⟨(59/210), (79/280)⟩, ⟨0, (1/8)⟩, strip236From16.certified 2 (by decide +kernel)⟩

def strip236Cell19 : CountRectangle :=
  ⟨19, 4, ⟨(59/210), (473/1680)⟩, ⟨(1/8), (5/32)⟩, strip236From16.certified 3 (by decide +kernel)⟩

def strip236Cell20 : CountRectangle :=
  ⟨20, 4, ⟨(59/210), (9/32)⟩, ⟨(5/32), (3/16)⟩, strip236From16.certified 4 (by decide +kernel)⟩

def strip236Cell21 : CountRectangle :=
  ⟨21, 4, ⟨(9/32), (473/1680)⟩, ⟨(5/32), (3/16)⟩, strip236From16.certified 5 (by decide +kernel)⟩

def strip236Cell22 : CountRectangle :=
  ⟨22, 4, ⟨(473/1680), (79/280)⟩, ⟨(1/8), (5/32)⟩, strip236From16.certified 6 (by decide +kernel)⟩

def strip236Cell23 : CountRectangle :=
  ⟨23, 4, ⟨(473/1680), (947/3360)⟩, ⟨(5/32), (3/16)⟩, strip236From16.certified 7 (by decide +kernel)⟩

def strip236Cell24 : CountRectangle :=
  ⟨24, 4, ⟨(947/3360), (79/280)⟩, ⟨(5/32), (3/16)⟩, strip236From16.certified 8 (by decide +kernel)⟩

def strip236Cell25 : CountRectangle :=
  ⟨25, 5, ⟨(59/210), (79/280)⟩, ⟨(-13/16), (-3/4)⟩, strip236From16.certified 9 (by decide +kernel)⟩

def strip236Cell26 : CountRectangle :=
  ⟨26, 5, ⟨(59/210), (79/280)⟩, ⟨(-3/4), (-1/2)⟩, strip236From16.certified 10 (by decide +kernel)⟩

def strip236Cell27 : CountRectangle :=
  ⟨27, 5, ⟨(59/210), (79/280)⟩, ⟨(-5/8), (-1/2)⟩, strip236From16.certified 11 (by decide +kernel)⟩

def strip236Cell28 : CountRectangle :=
  ⟨28, 5, ⟨(59/210), (79/280)⟩, ⟨(-1/2), 0⟩, strip236From16.certified 12 (by decide +kernel)⟩

def strip236Cell29 : CountRectangle :=
  ⟨29, 5, ⟨(59/210), (79/280)⟩, ⟨(-3/4), (-1/2)⟩, strip236From16.certified 13 (by decide +kernel)⟩

def strip236Cell30 : CountRectangle :=
  ⟨30, 5, ⟨(59/210), (79/280)⟩, ⟨(-1/2), 0⟩, strip236From16.certified 14 (by decide +kernel)⟩

def strip236Box0 : CountCover :=
  ⟨⟨⟨(59/210), (79/280)⟩, ⟨(-170191/100000), (-15931/20000)⟩, (21909/100000), (86607/100000), (54993/100000), (82963/100000), (21909/100000), (14477/100000), (6484819323545930916395716401305531997030903955778907456/4987619444245631726640244719424931597619232174755859375), ⟨(4494642817/10000000000), (465987409/1000000000)⟩, ⟨(-79306863125119/100000000000000), (-71604154717627/200000000000000)⟩⟩,
   [⟨⟨(59/210), (79/280)⟩, [strip236Cell0, strip236Cell1, strip236Cell2, strip236Cell3]⟩]⟩

theorem strip236Box0_checked : strip236Box0.check 15 = true := by decide +kernel

def strip236Box1 : CountCover :=
  ⟨⟨⟨(59/210), (79/280)⟩, ⟨(-169779/100000), (-15931/20000)⟩, (21159/100000), (2181/2500), (5207/10000), (79277/100000), (21159/100000), (13281/100000), (1472202578271928791114105987553215201750995421967684089/1135932389603006419290721350303193987697117196142578125), ⟨(4494642817/10000000000), (2327253023/5000000000)⟩, ⟨(-395118690991917/500000000000000), (-71604154717627/200000000000000)⟩⟩,
   [⟨⟨(59/210), (79/280)⟩, [strip236Cell4, strip236Cell5, strip236Cell6]⟩]⟩

theorem strip236Box1_checked : strip236Box1.check 15 = true := by decide +kernel

def strip236Box2 : CountCover :=
  ⟨⟨⟨(59/210), (79/280)⟩, ⟨(-9957/12500), (9623/25000)⟩, (16107/100000), (45141/50000), (8811/20000), (17283/25000), (16107/100000), (5081/50000), (2218453750256344713615877959673279030259124932193281/1698402634339829060142514823028861810743725195312500), ⟨(4494642817/10000000000), (4618184333/10000000000)⟩, ⟨(-45983261403681/125000000000000), (44440787836459/250000000000000)⟩⟩,
   [⟨⟨(59/210), (79/280)⟩, [strip236Cell7, strip236Cell8, strip236Cell9]⟩]⟩

theorem strip236Box2_checked : strip236Box2.check 15 = true := by decide +kernel

def strip236Box3 : CountCover :=
  ⟨⟨⟨(59/210), (79/280)⟩, ⟨(-9957/12500), (9623/25000)⟩, (807/4000), (21947/25000), (50863/100000), (19019/25000), (807/4000), (12891/100000), (754849821996575678964305820233162741014982265473973900021/580296399185935055468630842050554498789243391180078125000), ⟨(4494642817/10000000000), (4647453769/10000000000)⟩, ⟨(-46274697177933/125000000000000), (44722447619087/250000000000000)⟩⟩,
   [⟨⟨(59/210), (473/1680)⟩, [strip236Cell10, strip236Cell11, strip236Cell12, strip236Cell14, strip236Cell16]⟩,
    ⟨⟨(473/1680), (79/280)⟩, [strip236Cell10, strip236Cell11, strip236Cell13, strip236Cell15, strip236Cell16]⟩]⟩

theorem strip236Box3_checked : strip236Box3.check 15 = true := by decide +kernel

def strip236Box4 : CountCover :=
  ⟨⟨⟨(59/210), (79/280)⟩, ⟨(-9957/12500), (9623/25000)⟩, (1139/5000), (86723/100000), (5539/12500), (77299/100000), (1139/5000), (3497/25000), (12961/9600), ⟨(4494642817/10000000000), (1166525107/2500000000)⟩, ⟨(-11615090490399/31250000000000), (11225471104661/62500000000000)⟩⟩,
   [⟨⟨(59/210), (9/32)⟩, [strip236Cell17, strip236Cell18, strip236Cell19, strip236Cell20, strip236Cell25, strip236Cell26]⟩,
    ⟨⟨(9/32), (473/1680)⟩, [strip236Cell17, strip236Cell18, strip236Cell19, strip236Cell21, strip236Cell25, strip236Cell26]⟩,
    ⟨⟨(473/1680), (947/3360)⟩, [strip236Cell17, strip236Cell18, strip236Cell22, strip236Cell23, strip236Cell25, strip236Cell26]⟩,
    ⟨⟨(947/3360), (79/280)⟩, [strip236Cell17, strip236Cell18, strip236Cell22, strip236Cell24, strip236Cell25, strip236Cell26]⟩]⟩

theorem strip236Box4_checked : strip236Box4.check 15 = true := by decide +kernel

def strip236Box5 : CountCover :=
  ⟨⟨⟨(59/210), (79/280)⟩, ⟨(38491/100000), (156639/100000)⟩, (463/2000), (10717/12500), (13847/25000), (16579/20000), (463/2000), (769/5000), (2162104941142644334988152590523436500265095951687237057/1664595939257782793257668987044996018672712492089843750), ⟨(4494642817/10000000000), (4668742857/10000000000)⟩, ⟨(173003296669147/1000000000000000), (731307212377623/1000000000000000)⟩⟩,
   [⟨⟨(59/210), (79/280)⟩, [strip236Cell27, strip236Cell28]⟩]⟩

theorem strip236Box5_checked : strip236Box5.check 15 = true := by decide +kernel

def strip236Box6 : CountCover :=
  ⟨⟨⟨(59/210), (79/280)⟩, ⟨(38491/100000), (156639/100000)⟩, (22619/100000), (17247/20000), (52619/100000), (39667/50000), (22619/100000), (893/6250), (101237710774813658053814889785724211961611022465973493137/78225457937633164655508291203272155185423475751367187500), ⟨(4494642817/10000000000), (2332475073/5000000000)⟩, ⟨(173003296669147/1000000000000000), (365356562959647/500000000000000)⟩⟩,
   [⟨⟨(59/210), (79/280)⟩, [strip236Cell29, strip236Cell30]⟩]⟩

theorem strip236Box6_checked : strip236Box6.check 15 = true := by decide +kernel

def strip236Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip236Box0, strip236Box0_checked⟩,
   ⟨strip236Box1, strip236Box1_checked⟩,
   ⟨strip236Box2, strip236Box2_checked⟩,
   ⟨strip236Box3, strip236Box3_checked⟩,
   ⟨strip236Box4, strip236Box4_checked⟩,
   ⟨strip236Box5, strip236Box5_checked⟩,
   ⟨strip236Box6, strip236Box6_checked⟩]

end Sharp.Step15.CountPlacement
