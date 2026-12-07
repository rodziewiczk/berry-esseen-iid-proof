module

public import Step15.Cover.Strip231

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip231Cell0 : CountRectangle :=
  ⟨0, 4, ⟨(11/40), (29/105)⟩, ⟨(-3/4), (-1/2)⟩, strip231From0.certified 0 (by decide +kernel)⟩

def strip231Cell1 : CountRectangle :=
  ⟨1, 4, ⟨(11/40), (29/105)⟩, ⟨(-1/2), (-3/8)⟩, strip231From0.certified 1 (by decide +kernel)⟩

def strip231Cell2 : CountRectangle :=
  ⟨2, 4, ⟨(11/40), (29/105)⟩, ⟨(-3/8), (-5/16)⟩, strip231From0.certified 2 (by decide +kernel)⟩

def strip231Cell3 : CountRectangle :=
  ⟨3, 4, ⟨(11/40), (29/105)⟩, ⟨(-5/16), (-1/4)⟩, strip231From0.certified 3 (by decide +kernel)⟩

def strip231Cell4 : CountRectangle :=
  ⟨4, 4, ⟨(11/40), (29/105)⟩, ⟨(-1/4), 0⟩, strip231From0.certified 4 (by decide +kernel)⟩

def strip231Cell5 : CountRectangle :=
  ⟨5, 4, ⟨(11/40), (29/105)⟩, ⟨(-3/4), (-1/2)⟩, strip231From0.certified 5 (by decide +kernel)⟩

def strip231Cell6 : CountRectangle :=
  ⟨6, 4, ⟨(11/40), (29/105)⟩, ⟨(-1/2), (-3/8)⟩, strip231From0.certified 6 (by decide +kernel)⟩

def strip231Cell7 : CountRectangle :=
  ⟨7, 4, ⟨(11/40), (29/105)⟩, ⟨(-3/8), (-1/4)⟩, strip231From0.certified 7 (by decide +kernel)⟩

def strip231Cell8 : CountRectangle :=
  ⟨8, 4, ⟨(11/40), (29/105)⟩, ⟨(-1/4), 0⟩, strip231From0.certified 8 (by decide +kernel)⟩

def strip231Cell9 : CountRectangle :=
  ⟨9, 4, ⟨(11/40), (29/105)⟩, ⟨(-1/2), 0⟩, strip231From0.certified 9 (by decide +kernel)⟩

def strip231Cell10 : CountRectangle :=
  ⟨10, 4, ⟨(11/40), (29/105)⟩, ⟨0, (1/4)⟩, strip231From0.certified 10 (by decide +kernel)⟩

def strip231Cell11 : CountRectangle :=
  ⟨11, 4, ⟨(11/40), (29/105)⟩, ⟨(1/4), (1/2)⟩, strip231From0.certified 11 (by decide +kernel)⟩

def strip231Cell12 : CountRectangle :=
  ⟨12, 4, ⟨(11/40), (29/105)⟩, ⟨(-1/4), 0⟩, strip231From0.certified 12 (by decide +kernel)⟩

def strip231Cell13 : CountRectangle :=
  ⟨13, 4, ⟨(11/40), (29/105)⟩, ⟨0, (1/8)⟩, strip231From0.certified 13 (by decide +kernel)⟩

def strip231Cell14 : CountRectangle :=
  ⟨14, 4, ⟨(11/40), (29/105)⟩, ⟨(1/8), (3/16)⟩, strip231From0.certified 14 (by decide +kernel)⟩

def strip231Cell15 : CountRectangle :=
  ⟨15, 5, ⟨(11/40), (29/105)⟩, ⟨(-13/16), (-3/4)⟩, strip231From0.certified 15 (by decide +kernel)⟩

def strip231Cell16 : CountRectangle :=
  ⟨16, 5, ⟨(11/40), (29/105)⟩, ⟨(-3/4), (-1/2)⟩, strip231From16.certified 0 (by decide +kernel)⟩

def strip231Cell17 : CountRectangle :=
  ⟨17, 5, ⟨(11/40), (29/105)⟩, ⟨(-3/4), (-1/2)⟩, strip231From16.certified 1 (by decide +kernel)⟩

def strip231Cell18 : CountRectangle :=
  ⟨18, 5, ⟨(11/40), (29/105)⟩, ⟨(-1/2), 0⟩, strip231From16.certified 2 (by decide +kernel)⟩

def strip231Cell19 : CountRectangle :=
  ⟨19, 5, ⟨(11/40), (463/1680)⟩, ⟨(-3/4), (-11/16)⟩, strip231From16.certified 3 (by decide +kernel)⟩

def strip231Cell20 : CountRectangle :=
  ⟨20, 5, ⟨(463/1680), (29/105)⟩, ⟨(-3/4), (-11/16)⟩, strip231From16.certified 4 (by decide +kernel)⟩

def strip231Cell21 : CountRectangle :=
  ⟨21, 5, ⟨(11/40), (29/105)⟩, ⟨(-11/16), (-5/8)⟩, strip231From16.certified 5 (by decide +kernel)⟩

def strip231Cell22 : CountRectangle :=
  ⟨22, 5, ⟨(11/40), (29/105)⟩, ⟨(-5/8), (-1/2)⟩, strip231From16.certified 6 (by decide +kernel)⟩

def strip231Cell23 : CountRectangle :=
  ⟨23, 5, ⟨(11/40), (29/105)⟩, ⟨(-1/2), 0⟩, strip231From16.certified 7 (by decide +kernel)⟩

def strip231Box0 : CountCover :=
  ⟨⟨⟨(11/40), (29/105)⟩, ⟨(-85437/50000), (-80761/100000)⟩, (5677/25000), (21547/25000), (57159/100000), (85657/100000), (5677/25000), (589/4000), (38208636903125483065023696342844643498450281095293/29044961857825774744198092243887618413575000000000), ⟨(2232571387/5000000000), (185493057/400000000)⟩, ⟨(-15847970310909/20000000000000), (-180304697785507/500000000000000)⟩⟩,
   [⟨⟨(11/40), (29/105)⟩, [strip231Cell0, strip231Cell1, strip231Cell2, strip231Cell3, strip231Cell4]⟩]⟩

theorem strip231Box0_checked : strip231Box0.check 15 = true := by decide +kernel

def strip231Box1 : CountCover :=
  ⟨⟨⟨(11/40), (29/105)⟩, ⟨(-85297/50000), (-80761/100000)⟩, (11073/50000), (86741/100000), (27193/50000), (2562/3125), (11073/50000), (3393/25000), (10720952982012762403511399398752556861339172896799404233691799/8181562086655008599178383103861191512824017218853100000000000), ⟨(2232571387/5000000000), (231664249/500000000)⟩, ⟨(-19760265446953/25000000000000), (-180304697785507/500000000000000)⟩⟩,
   [⟨⟨(11/40), (29/105)⟩, [strip231Cell5, strip231Cell6, strip231Cell7, strip231Cell8]⟩]⟩

theorem strip231Box1_checked : strip231Box1.check 15 = true := by decide +kernel

def strip231Box2 : CountCover :=
  ⟨⟨⟨(11/40), (29/105)⟩, ⟨(-40381/50000), (7551/20000)⟩, (15751/100000), (22643/25000), (43111/100000), (16917/25000), (15751/100000), (2411/25000), (16683986187360052644852084642580606504215121472086466020111/12599781024076755944498467181322711956685101906775000000000), ⟨(2232571387/5000000000), (917409317/2000000000)⟩, ⟨(-37045905629777/100000000000000), (6927357752667/40000000000000)⟩⟩,
   [⟨⟨(11/40), (29/105)⟩, [strip231Cell9, strip231Cell10, strip231Cell11]⟩]⟩

theorem strip231Box2_checked : strip231Box2.check 15 = true := by decide +kernel

def strip231Box3 : CountCover :=
  ⟨⟨⟨(11/40), (29/105)⟩, ⟨(-40381/50000), (7551/20000)⟩, (2547/12500), (87783/100000), (23951/50000), (72741/100000), (2547/12500), (12427/100000), (649798186324408308194229440561574307617248228022468642582813/494068805466433504740476346122780178352833461335325000000000), ⟨(2232571387/5000000000), (288783343/625000000)⟩, ⟨(-11661360173683/31250000000000), (2180603022993/12500000000000)⟩⟩,
   [⟨⟨(11/40), (29/105)⟩, [strip231Cell12, strip231Cell13, strip231Cell14, strip231Cell15, strip231Cell16]⟩]⟩

theorem strip231Box3_checked : strip231Box3.check 15 = true := by decide +kernel

def strip231Box4 : CountCover :=
  ⟨⟨⟨(11/40), (29/105)⟩, ⟨(18877/50000), (15627/10000)⟩, (11667/50000), (85749/100000), (57291/100000), (4263/5000), (11667/50000), (7583/50000), (19050981184238127942254375867471833744591000088693/14490424114819947856384215139794373930762500000000), ⟨(2232571387/5000000000), (1160455991/2500000000)⟩, ⟨(42144250072399/250000000000000), (18134445771357/25000000000000)⟩⟩,
   [⟨⟨(11/40), (29/105)⟩, [strip231Cell17, strip231Cell18]⟩]⟩

theorem strip231Box4_checked : strip231Box4.check 15 = true := by decide +kernel

def strip231Box5 : CountCover :=
  ⟨⟨⟨(11/40), (29/105)⟩, ⟨(18877/50000), (15627/10000)⟩, (25307/100000), (2113/2500), (55699/100000), (82477/100000), (25307/100000), (3941/25000), (58184430585872362967612721580250374737960186113/44561173292672098705040830139001432600781250000), ⟨(2232571387/5000000000), (36374771/78125000)⟩, ⟨(42144250072399/250000000000000), (568428546417/781250000000)⟩⟩,
   [⟨⟨(11/40), (463/1680)⟩, [strip231Cell19, strip231Cell21, strip231Cell22, strip231Cell23]⟩,
    ⟨⟨(463/1680), (29/105)⟩, [strip231Cell20, strip231Cell21, strip231Cell22, strip231Cell23]⟩]⟩

theorem strip231Box5_checked : strip231Box5.check 15 = true := by decide +kernel

def strip231Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip231Box0, strip231Box0_checked⟩,
   ⟨strip231Box1, strip231Box1_checked⟩,
   ⟨strip231Box2, strip231Box2_checked⟩,
   ⟨strip231Box3, strip231Box3_checked⟩,
   ⟨strip231Box4, strip231Box4_checked⟩,
   ⟨strip231Box5, strip231Box5_checked⟩]

end Sharp.Step15.CountPlacement
