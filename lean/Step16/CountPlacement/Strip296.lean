module

public import Step16.Cover.Strip296

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip296Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(37/105), (99/280)⟩, ⟨(-1/2), 0⟩, strip296From0.certified 0 (by decide +kernel)⟩

def strip296Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(37/105), (99/280)⟩, ⟨0, (1/2)⟩, strip296From0.certified 1 (by decide +kernel)⟩

def strip296Cell2 : CountRectangle :=
  ⟨2, 6, ⟨(37/105), (99/280)⟩, ⟨(-3/4), (-1/2)⟩, strip296From0.certified 2 (by decide +kernel)⟩

def strip296Cell3 : CountRectangle :=
  ⟨3, 6, ⟨(37/105), (99/280)⟩, ⟨(-1/2), (-1/4)⟩, strip296From0.certified 3 (by decide +kernel)⟩

def strip296Cell4 : CountRectangle :=
  ⟨4, 6, ⟨(37/105), (99/280)⟩, ⟨(-1/4), 0⟩, strip296From0.certified 4 (by decide +kernel)⟩

def strip296Cell5 : CountRectangle :=
  ⟨5, 6, ⟨(37/105), (99/280)⟩, ⟨(-1/2), 0⟩, strip296From0.certified 5 (by decide +kernel)⟩

def strip296Cell6 : CountRectangle :=
  ⟨6, 6, ⟨(37/105), (99/280)⟩, ⟨0, (1/2)⟩, strip296From0.certified 6 (by decide +kernel)⟩

def strip296Box0 : CountCover :=
  ⟨⟨⟨(37/105), (99/280)⟩, ⟨(-146827/100000), (-9503/12500)⟩, (10773/100000), (46517/50000), (3697/10000), (14181/25000), (10773/100000), (1813/20000), (198721638779/175000000000), ⟨(4777118553/10000000000), (1212672149/2500000000)⟩, ⟨(-178053013621223/250000000000000), (-45396957609159/125000000000000)⟩⟩,
   [⟨⟨(37/105), (99/280)⟩, [strip296Cell0, strip296Cell1]⟩]⟩

theorem strip296Box0_checked : strip296Box0.check 16 = true := by decide +kernel

def strip296Box1 : CountCover :=
  ⟨⟨⟨(37/105), (99/280)⟩, ⟨(-3041/4000), (36937/100000)⟩, (531/3125), (17829/20000), (42499/100000), (12621/20000), (531/3125), (441/3125), (198721638779/175000000000), ⟨(4777118553/10000000000), (4890589673/10000000000)⟩, ⟨(-14872283195593/40000000000000), (180643710751601/1000000000000000)⟩⟩,
   [⟨⟨(37/105), (99/280)⟩, [strip296Cell2, strip296Cell3, strip296Cell4]⟩]⟩

theorem strip296Box1_checked : strip296Box1.check 16 = true := by decide +kernel

def strip296Box2 : CountCover :=
  ⟨⟨⟨(37/105), (99/280)⟩, ⟨(4617/12500), (13229/12500)⟩, (421/5000), (1181/1250), (43/125), (54299/100000), (421/5000), (7163/100000), (198721638779/175000000000), ⟨(4777118553/10000000000), (302219119/625000000)⟩, ⟨(22055956359201/125000000000000), (3998056725251/7812500000000)⟩⟩,
   [⟨⟨(37/105), (99/280)⟩, [strip296Cell5, strip296Cell6]⟩]⟩

theorem strip296Box2_checked : strip296Box2.check 16 = true := by decide +kernel

def strip296Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip296Box0, strip296Box0_checked⟩,
   ⟨strip296Box1, strip296Box1_checked⟩,
   ⟨strip296Box2, strip296Box2_checked⟩]

end Sharp.Step16.CountPlacement
