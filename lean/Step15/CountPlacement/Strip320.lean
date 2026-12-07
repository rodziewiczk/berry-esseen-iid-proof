module

public import Step15.Cover.Strip320

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip320Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(8/21), (107/280)⟩, ⟨(-1/2), 0⟩, strip320From0.certified 0 (by decide +kernel)⟩

def strip320Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(8/21), (107/280)⟩, ⟨0, (1/2)⟩, strip320From0.certified 1 (by decide +kernel)⟩

def strip320Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(8/21), (107/280)⟩, ⟨(1/4), (1/2)⟩, strip320From0.certified 2 (by decide +kernel)⟩

def strip320Cell3 : CountRectangle :=
  ⟨3, 6, ⟨(8/21), (107/280)⟩, ⟨(-1/2), 0⟩, strip320From0.certified 3 (by decide +kernel)⟩

def strip320Cell4 : CountRectangle :=
  ⟨4, 6, ⟨(8/21), (107/280)⟩, ⟨(-3/4), (-1/2)⟩, strip320From0.certified 4 (by decide +kernel)⟩

def strip320Cell5 : CountRectangle :=
  ⟨5, 6, ⟨(8/21), (107/280)⟩, ⟨(-1/2), (-1/4)⟩, strip320From0.certified 5 (by decide +kernel)⟩

def strip320Cell6 : CountRectangle :=
  ⟨6, 6, ⟨(8/21), (107/280)⟩, ⟨(-1/4), (-1/8)⟩, strip320From0.certified 6 (by decide +kernel)⟩

def strip320Cell7 : CountRectangle :=
  ⟨7, 6, ⟨(8/21), (107/280)⟩, ⟨(-1/8), (-1/16)⟩, strip320From0.certified 7 (by decide +kernel)⟩

def strip320Cell8 : CountRectangle :=
  ⟨8, 6, ⟨(1432913256133309/3750000000000000), (107/280)⟩, ⟨(-1/16), 0⟩, strip320From0.certified 8 (by decide +kernel)⟩

def strip320Cell9 : CountRectangle :=
  ⟨9, 6, ⟨(8/21), (107/280)⟩, ⟨(-1/2), 0⟩, strip320From0.certified 9 (by decide +kernel)⟩

def strip320Cell10 : CountRectangle :=
  ⟨10, 6, ⟨(8/21), (107/280)⟩, ⟨0, (1/2)⟩, strip320From0.certified 10 (by decide +kernel)⟩

def strip320Box0 : CountCover :=
  ⟨⟨⟨(8/21), (107/280)⟩, ⟨(-38377/25000), (-38197/50000)⟩, (10929/100000), (46157/50000), (19629/50000), (13931/25000), (10929/100000), (5051/50000), (3041267037127/2800000000000), ⟨(242810453/500000000), (4933514913/10000000000)⟩, ⟨(-189333501816201/250000000000000), (-9274630873241/25000000000000)⟩⟩,
   [⟨⟨(8/21), (107/280)⟩, [strip320Cell0, strip320Cell1]⟩]⟩

theorem strip320Box0_checked : strip320Box0.check 15 = true := by decide +kernel

def strip320Box1 : CountCover :=
  ⟨⟨⟨(8/21), (107/280)⟩, ⟨(-15279/20000), (20333/50000)⟩, (701/6250), (45933/50000), (9299/25000), (27043/50000), (701/6250), (5197/50000), (3041267037127/2800000000000), ⟨(242810453/500000000), (4935453649/10000000000)⟩, ⟨(-75408796303071/200000000000000), (100352579045117/500000000000000)⟩⟩,
   [⟨⟨(8/21), (107/280)⟩, [strip320Cell2, strip320Cell3]⟩]⟩

theorem strip320Box1_checked : strip320Box1.check 15 = true := by decide +kernel

def strip320Box2 : CountCover :=
  ⟨⟨⟨(8/21), (107/280)⟩, ⟨(-15279/20000), (20333/50000)⟩, (30177/100000), (77633/100000), (2687/4000), (4629/5000), (30177/100000), (14651/50000), (42083/32000), ⟨(242810453/500000000), (2530946927/5000000000)⟩, ⟨(-38670338097633/100000000000000), (51461743866691/250000000000000)⟩⟩,
   [⟨⟨(8/21), (1432913256133309/3750000000000000)⟩, [strip320Cell4, strip320Cell5, strip320Cell6, strip320Cell7]⟩,
    ⟨⟨(1432913256133309/3750000000000000), (107/280)⟩, [strip320Cell4, strip320Cell5, strip320Cell6, strip320Cell7, strip320Cell8]⟩]⟩

theorem strip320Box2_checked : strip320Box2.check 15 = true := by decide +kernel

def strip320Box3 : CountCover :=
  ⟨⟨⟨(8/21), (107/280)⟩, ⟨(8133/20000), (95829/100000)⟩, (1597/25000), (95283/100000), (6599/20000), (49211/100000), (1597/25000), (187/3125), (3041267037127/2800000000000), ⟨(242810453/500000000), (4902737609/10000000000)⟩, ⟨(1974777414249/10000000000000), (469824442332861/1000000000000000)⟩⟩,
   [⟨⟨(8/21), (107/280)⟩, [strip320Cell9, strip320Cell10]⟩]⟩

theorem strip320Box3_checked : strip320Box3.check 15 = true := by decide +kernel

def strip320Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip320Box0, strip320Box0_checked⟩,
   ⟨strip320Box1, strip320Box1_checked⟩,
   ⟨strip320Box2, strip320Box2_checked⟩,
   ⟨strip320Box3, strip320Box3_checked⟩]

end Sharp.Step15.CountPlacement
