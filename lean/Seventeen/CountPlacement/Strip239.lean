module

public import Seventeen.Cover.Strip239

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip239Cell0 : CountRectangle :=
  ⟨0, 4, ⟨(239/840), (2/7)⟩, ⟨0, (1/8)⟩, strip239From0.certified 0 (by decide +kernel)⟩

def strip239Cell1 : CountRectangle :=
  ⟨1, 4, ⟨(239/840), (2/7)⟩, ⟨(1/8), (3/16)⟩, strip239From0.certified 1 (by decide +kernel)⟩

def strip239Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(239/840), (2/7)⟩, ⟨(-13/16), (-3/4)⟩, strip239From0.certified 2 (by decide +kernel)⟩

def strip239Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(239/840), (2/7)⟩, ⟨(-3/4), (-1/2)⟩, strip239From0.certified 3 (by decide +kernel)⟩

def strip239Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(19385776780719/68000000000000), (2/7)⟩, ⟨(-1/2), 0⟩, strip239From0.certified 4 (by decide +kernel)⟩

def strip239Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(239/840), (1214256837257407/4250000000000000)⟩, ⟨(-3/4), (-1/2)⟩, strip239From0.certified 5 (by decide +kernel)⟩

def strip239Cell6 : CountRectangle :=
  ⟨6, 5, ⟨(239/840), (2/7)⟩, ⟨(-1/2), (-1/4)⟩, strip239From0.certified 6 (by decide +kernel)⟩

def strip239Cell7 : CountRectangle :=
  ⟨7, 5, ⟨(239/840), (2/7)⟩, ⟨(-1/4), 0⟩, strip239From0.certified 7 (by decide +kernel)⟩

def strip239Cell8 : CountRectangle :=
  ⟨8, 5, ⟨(1209666687427949/4250000000000000), (2/7)⟩, ⟨0, (1/4)⟩, strip239From0.certified 8 (by decide +kernel)⟩

def strip239Cell9 : CountRectangle :=
  ⟨9, 5, ⟨(239/840), (96869030607501/340000000000000)⟩, ⟨(-1/2), 0⟩, strip239From0.certified 9 (by decide +kernel)⟩

def strip239Cell10 : CountRectangle :=
  ⟨10, 5, ⟨(239/840), (2/7)⟩, ⟨0, (1/2)⟩, strip239From0.certified 10 (by decide +kernel)⟩

def strip239Box0 : CountCover :=
  ⟨⟨⟨(239/840), (2/7)⟩, ⟨(-20807/12500), (-15357/20000)⟩, (17357/100000), (22713/25000), (2891/6250), (72263/100000), (17357/100000), (10977/100000), (262485965525750368684696448498405245521171429938908234655713/202638705859399508137730748779536380621925216220955375000000), ⟨(90237467/200000000), (185166577/400000000)⟩, ⟨(-3852760967639/5000000000000), (-1385776780719/4000000000000)⟩⟩,
   [⟨⟨(239/840), (19385776780719/68000000000000)⟩, [strip239Cell0, strip239Cell1, strip239Cell2, strip239Cell3]⟩,
    ⟨⟨(19385776780719/68000000000000), (2/7)⟩, [strip239Cell0, strip239Cell1, strip239Cell2, strip239Cell3, strip239Cell4]⟩]⟩

theorem strip239Box0_checked : strip239Box0.check 17 = true := by decide +kernel

def strip239Box1 : CountCover :=
  ⟨⟨⟨(239/840), (2/7)⟩, ⟨(-38393/50000), (17349/50000)⟩, (20587/100000), (44521/50000), (48613/100000), (2941/4000), (20587/100000), (3289/25000), (269577080697607485523952532008906533120844561319807466863857/208579044947270092327982615602754054663102452493527125000000), ⟨(90237467/200000000), (2324820599/5000000000)⟩, ⟨(-89256837257407/250000000000000), (40333312572051/250000000000000)⟩⟩,
   [⟨⟨(239/840), (1209666687427949/4250000000000000)⟩, [strip239Cell5, strip239Cell6, strip239Cell7]⟩,
    ⟨⟨(1209666687427949/4250000000000000), (1214256837257407/4250000000000000)⟩, [strip239Cell5, strip239Cell6, strip239Cell7, strip239Cell8]⟩,
    ⟨⟨(1214256837257407/4250000000000000), (2/7)⟩, [strip239Cell6, strip239Cell7, strip239Cell8]⟩]⟩

theorem strip239Box1_checked : strip239Box1.check 17 = true := by decide +kernel

def strip239Box2 : CountCover :=
  ⟨⟨⟨(239/840), (2/7)⟩, ⟨(34697/100000), (136093/100000)⟩, (13667/100000), (9277/10000), (21187/50000), (68339/100000), (13667/100000), (8693/100000), (19331856231446686534625784482524913329597146942721/14871312600746535188341973043137749408490750000000), ⟨(90237467/200000000), (921132009/2000000000)⟩, ⟨(3130969392499/20000000000000), (125359618500837/200000000000000)⟩⟩,
   [⟨⟨(239/840), (96869030607501/340000000000000)⟩, [strip239Cell9, strip239Cell10]⟩,
    ⟨⟨(96869030607501/340000000000000), (2/7)⟩, [strip239Cell10]⟩]⟩

theorem strip239Box2_checked : strip239Box2.check 17 = true := by decide +kernel

def strip239Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip239Box0, strip239Box0_checked⟩,
   ⟨strip239Box1, strip239Box1_checked⟩,
   ⟨strip239Box2, strip239Box2_checked⟩]

end Sharp.Seventeen.CountPlacement
