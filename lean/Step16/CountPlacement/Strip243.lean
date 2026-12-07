module

public import Step16.Cover.Strip243

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip243Cell0 : CountRectangle :=
  ⟨0, 4, ⟨(81/280), (61/210)⟩, ⟨(-1/2), 0⟩, strip243From0.certified 0 (by decide +kernel)⟩

def strip243Cell1 : CountRectangle :=
  ⟨1, 4, ⟨(81/280), (61/210)⟩, ⟨0, (1/8)⟩, strip243From0.certified 1 (by decide +kernel)⟩

def strip243Cell2 : CountRectangle :=
  ⟨2, 4, ⟨(81/280), (61/210)⟩, ⟨(1/8), (3/16)⟩, strip243From0.certified 2 (by decide +kernel)⟩

def strip243Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(81/280), (61/210)⟩, ⟨(-13/16), (-3/4)⟩, strip243From0.certified 3 (by decide +kernel)⟩

def strip243Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(81/280), (61/210)⟩, ⟨(-3/4), (-1/2)⟩, strip243From0.certified 4 (by decide +kernel)⟩

def strip243Cell5 : CountRectangle :=
  ⟨5, 4, ⟨(81/280), (61/210)⟩, ⟨(-1/2), 0⟩, strip243From0.certified 5 (by decide +kernel)⟩

def strip243Cell6 : CountRectangle :=
  ⟨6, 4, ⟨(81/280), (61/210)⟩, ⟨0, (1/8)⟩, strip243From0.certified 6 (by decide +kernel)⟩

def strip243Cell7 : CountRectangle :=
  ⟨7, 4, ⟨(81/280), (487/1680)⟩, ⟨(1/8), (3/16)⟩, strip243From0.certified 7 (by decide +kernel)⟩

def strip243Cell8 : CountRectangle :=
  ⟨8, 4, ⟨(487/1680), (61/210)⟩, ⟨(1/8), (3/16)⟩, strip243From0.certified 8 (by decide +kernel)⟩

def strip243Cell9 : CountRectangle :=
  ⟨9, 5, ⟨(81/280), (487/1680)⟩, ⟨(-13/16), (-3/4)⟩, strip243From0.certified 9 (by decide +kernel)⟩

def strip243Cell10 : CountRectangle :=
  ⟨10, 5, ⟨(487/1680), (61/210)⟩, ⟨(-13/16), (-3/4)⟩, strip243From0.certified 10 (by decide +kernel)⟩

def strip243Cell11 : CountRectangle :=
  ⟨11, 5, ⟨(81/280), (61/210)⟩, ⟨(-3/4), (-1/2)⟩, strip243From0.certified 11 (by decide +kernel)⟩

def strip243Cell12 : CountRectangle :=
  ⟨12, 5, ⟨(81/280), (61/210)⟩, ⟨(-3/4), (-1/2)⟩, strip243From0.certified 12 (by decide +kernel)⟩

def strip243Cell13 : CountRectangle :=
  ⟨13, 5, ⟨(81/280), (61/210)⟩, ⟨(-1/2), (-1/4)⟩, strip243From0.certified 13 (by decide +kernel)⟩

def strip243Cell14 : CountRectangle :=
  ⟨14, 5, ⟨(81/280), (61/210)⟩, ⟨(-1/4), 0⟩, strip243From0.certified 14 (by decide +kernel)⟩

def strip243Cell15 : CountRectangle :=
  ⟨15, 5, ⟨(81/280), (139/480)⟩, ⟨(-3/4), (-23/32)⟩, strip243From0.certified 15 (by decide +kernel)⟩

def strip243Cell16 : CountRectangle :=
  ⟨16, 5, ⟨(139/480), (487/1680)⟩, ⟨(-3/4), (-23/32)⟩, strip243From16.certified 0 (by decide +kernel)⟩

def strip243Cell17 : CountRectangle :=
  ⟨17, 5, ⟨(81/280), (487/1680)⟩, ⟨(-23/32), (-11/16)⟩, strip243From16.certified 1 (by decide +kernel)⟩

def strip243Cell18 : CountRectangle :=
  ⟨18, 5, ⟨(487/1680), (24372260254150993/84000000000000000)⟩, ⟨(-3/4), (-23/32)⟩, strip243From16.certified 2 (by decide +kernel)⟩

def strip243Cell19 : CountRectangle :=
  ⟨19, 5, ⟨(24372260254150993/84000000000000000), (580821916864333/2000000000000000)⟩, ⟨(-3/4), (-23/32)⟩, strip243From16.certified 3 (by decide +kernel)⟩

def strip243Cell20 : CountRectangle :=
  ⟨20, 5, ⟨(487/1680), (61/210)⟩, ⟨(-23/32), (-11/16)⟩, strip243From16.certified 4 (by decide +kernel)⟩

def strip243Cell21 : CountRectangle :=
  ⟨21, 5, ⟨(81/280), (61/210)⟩, ⟨(-11/16), (-5/8)⟩, strip243From16.certified 5 (by decide +kernel)⟩

def strip243Cell22 : CountRectangle :=
  ⟨22, 5, ⟨(81/280), (61/210)⟩, ⟨(-5/8), (-1/2)⟩, strip243From16.certified 6 (by decide +kernel)⟩

def strip243Cell23 : CountRectangle :=
  ⟨23, 5, ⟨(81/280), (61/210)⟩, ⟨(-1/2), (-1/4)⟩, strip243From16.certified 7 (by decide +kernel)⟩

def strip243Cell24 : CountRectangle :=
  ⟨24, 5, ⟨(81/280), (61/210)⟩, ⟨(-1/4), 0⟩, strip243From16.certified 8 (by decide +kernel)⟩

def strip243Cell25 : CountRectangle :=
  ⟨25, 5, ⟨(81/280), (61/210)⟩, ⟨(-1/4), 0⟩, strip243From16.certified 9 (by decide +kernel)⟩

def strip243Cell26 : CountRectangle :=
  ⟨26, 5, ⟨(81/280), (61/210)⟩, ⟨0, (1/2)⟩, strip243From16.certified 10 (by decide +kernel)⟩

def strip243Box0 : CountCover :=
  ⟨⟨⟨(81/280), (61/210)⟩, ⟨(-33639/20000), (-77781/100000)⟩, (3409/20000), (2821/3125), (59/125), (36753/50000), (3409/20000), (5727/50000), (285793241515478794127620634739572103399903235395795088208918241/222403674894316741867346203787871983951415037199071587500000000), ⟨(4534307993/10000000000), (931134573/2000000000)⟩, ⟨(-31322435901147/40000000000000), (-352683010003533/1000000000000000)⟩⟩,
   [⟨⟨(81/280), (61/210)⟩, [strip243Cell0, strip243Cell1, strip243Cell2, strip243Cell3, strip243Cell4]⟩]⟩

theorem strip243Box0_checked : strip243Box0.check 16 = true := by decide +kernel

def strip243Box1 : CountCover :=
  ⟨⟨⟨(81/280), (61/210)⟩, ⟨(-1046/625), (-77781/100000)⟩, (19061/100000), (22299/25000), (24391/50000), (9373/12500), (19061/100000), (3073/25000), (792170375822655637247485950480341701074239184059724846763763233/619633424432242013728679577863830028556170078013739387500000000), ⟨(4534307993/10000000000), (933837027/2000000000)⟩, ⟨(-488396765121/625000000000), (-352683010003533/1000000000000000)⟩⟩,
   [⟨⟨(81/280), (487/1680)⟩, [strip243Cell5, strip243Cell6, strip243Cell7, strip243Cell9, strip243Cell11]⟩,
    ⟨⟨(487/1680), (61/210)⟩, [strip243Cell5, strip243Cell6, strip243Cell8, strip243Cell10, strip243Cell11]⟩]⟩

theorem strip243Box1_checked : strip243Box1.check 16 = true := by decide +kernel

def strip243Box2 : CountCover :=
  ⟨⟨⟨(81/280), (61/210)⟩, ⟨(-38891/50000), (17883/50000)⟩, (10229/50000), (88189/100000), (12483/25000), (3763/5000), (10229/50000), (13929/100000), (73758295589626923028707003795937310856910033119862284692682329/57496634319903247106212622027962489173091814692390631250000000), ⟨(4534307993/10000000000), (2339262829/5000000000)⟩, ⟨(-90976270682639/250000000000000), (41833037171007/250000000000000)⟩⟩,
   [⟨⟨(81/280), (61/210)⟩, [strip243Cell12, strip243Cell13, strip243Cell14]⟩]⟩

theorem strip243Box2_checked : strip243Box2.check 16 = true := by decide +kernel

def strip243Box3 : CountCover :=
  ⟨⟨⟨(81/280), (61/210)⟩, ⟨(-38891/50000), (17883/50000)⟩, (23197/100000), (43301/50000), (52109/100000), (19333/25000), (23197/100000), (381/2500), (823917636377971802678766931290806620390853201066753127341545753/646381227953440151326348915471439200540178922643569262500000000), ⟨(4534307993/10000000000), (1174196263/2500000000)⟩, ⟨(-45665666864333/125000000000000), (20998151771229/125000000000000)⟩⟩,
   [⟨⟨(81/280), (139/480)⟩, [strip243Cell15, strip243Cell17, strip243Cell21, strip243Cell22, strip243Cell23, strip243Cell24]⟩,
    ⟨⟨(139/480), (487/1680)⟩, [strip243Cell16, strip243Cell17, strip243Cell21, strip243Cell22, strip243Cell23, strip243Cell24]⟩,
    ⟨⟨(487/1680), (24372260254150993/84000000000000000)⟩, [strip243Cell18, strip243Cell20, strip243Cell21, strip243Cell22, strip243Cell23, strip243Cell24]⟩,
    ⟨⟨(24372260254150993/84000000000000000), (580821916864333/2000000000000000)⟩, [strip243Cell19, strip243Cell20, strip243Cell21, strip243Cell22, strip243Cell23, strip243Cell24]⟩,
    ⟨⟨(580821916864333/2000000000000000), (61/210)⟩, [strip243Cell20, strip243Cell21, strip243Cell22, strip243Cell23, strip243Cell24]⟩]⟩

theorem strip243Box3_checked : strip243Box3.check 16 = true := by decide +kernel

def strip243Box4 : CountCover :=
  ⟨⟨⟨(81/280), (61/210)⟩, ⟨(7153/20000), (4666/3125)⟩, (20703/100000), (88197/100000), (50487/100000), (38281/50000), (20703/100000), (13457/100000), (203296297089952749450792093953694188448356095693990542381702473/159228354948732717122823703120618375918307166813009918750000000), ⟨(4534307993/10000000000), (2340080919/5000000000)⟩, ⟨(32433905073929/200000000000000), (5459408784027/7812500000000)⟩⟩,
   [⟨⟨(81/280), (61/210)⟩, [strip243Cell25, strip243Cell26]⟩]⟩

theorem strip243Box4_checked : strip243Box4.check 16 = true := by decide +kernel

def strip243Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip243Box0, strip243Box0_checked⟩,
   ⟨strip243Box1, strip243Box1_checked⟩,
   ⟨strip243Box2, strip243Box2_checked⟩,
   ⟨strip243Box3, strip243Box3_checked⟩,
   ⟨strip243Box4, strip243Box4_checked⟩]

end Sharp.Step16.CountPlacement
