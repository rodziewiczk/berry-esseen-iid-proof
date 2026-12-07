module

public import Seventeen.Cover.Strip233

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip233Cell0 : CountRectangle :=
  ⟨0, 4, ⟨(233/840), (39/140)⟩, ⟨(-1/2), 0⟩, strip233From0.certified 0 (by decide +kernel)⟩

def strip233Cell1 : CountRectangle :=
  ⟨1, 4, ⟨(233/840), (39/140)⟩, ⟨0, (1/8)⟩, strip233From0.certified 1 (by decide +kernel)⟩

def strip233Cell2 : CountRectangle :=
  ⟨2, 4, ⟨(233/840), (39/140)⟩, ⟨(1/8), (3/16)⟩, strip233From0.certified 2 (by decide +kernel)⟩

def strip233Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(233/840), (39/140)⟩, ⟨(-13/16), (-3/4)⟩, strip233From0.certified 3 (by decide +kernel)⟩

def strip233Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(233/840), (39/140)⟩, ⟨(-3/4), (-1/2)⟩, strip233From0.certified 4 (by decide +kernel)⟩

def strip233Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(233/840), (39/140)⟩, ⟨(-3/4), (-1/2)⟩, strip233From0.certified 5 (by decide +kernel)⟩

def strip233Cell6 : CountRectangle :=
  ⟨6, 5, ⟨(233/840), (39/140)⟩, ⟨(-1/2), (-1/4)⟩, strip233From0.certified 6 (by decide +kernel)⟩

def strip233Cell7 : CountRectangle :=
  ⟨7, 5, ⟨(233/840), (39/140)⟩, ⟨(-1/4), 0⟩, strip233From0.certified 7 (by decide +kernel)⟩

def strip233Cell8 : CountRectangle :=
  ⟨8, 5, ⟨(233/840), (39/140)⟩, ⟨(-1/2), 0⟩, strip233From0.certified 8 (by decide +kernel)⟩

def strip233Cell9 : CountRectangle :=
  ⟨9, 5, ⟨(233/840), (39/140)⟩, ⟨0, (1/2)⟩, strip233From0.certified 9 (by decide +kernel)⟩

def strip233Box0 : CountCover :=
  ⟨⟨⟨(233/840), (39/140)⟩, ⟨(-16789/10000), (-38947/50000)⟩, (17383/100000), (4549/5000), (5881/12500), (4587/6250), (17383/100000), (10613/100000), (7709691214908783266904976894238972960223877985552620738209169/5860239229697210259650177222488396490335261488734880000000000), ⟨(895412217/2000000000), (4595592257/10000000000)⟩, ⟨(-77155398402773/100000000000000), (-34873619615499/100000000000000)⟩⟩,
   [⟨⟨(233/840), (39/140)⟩, [strip233Cell0, strip233Cell1, strip233Cell2, strip233Cell3, strip233Cell4]⟩]⟩

theorem strip233Box0_checked : strip233Box0.check 17 = true := by decide +kernel

def strip233Box1 : CountCover :=
  ⟨⟨⟨(233/840), (39/140)⟩, ⟨(-15579/20000), (33959/100000)⟩, (1067/5000), (44391/50000), (50157/100000), (301/400), (1067/5000), (6607/50000), (29321373969181166359811055030421160593998626875716245801877457/22361473533210228046428698704919736356620759035441640000000000), ⟨(895412217/2000000000), (2310423819/5000000000)⟩, ⟨(-35994092676201/100000000000000), (78459682469421/500000000000000)⟩⟩,
   [⟨⟨(233/840), (39/140)⟩, [strip233Cell5, strip233Cell6, strip233Cell7]⟩]⟩

theorem strip233Box1_checked : strip233Box1.check 17 = true := by decide +kernel

def strip233Box2 : CountCover :=
  ⟨⟨⟨(233/840), (39/140)⟩, ⟨(16979/50000), (35881/25000)⟩, (15253/100000), (46039/50000), (1399/3125), (3551/5000), (15253/100000), (9347/100000), (3994350303649997459088765858226945894220457692151109/3028743439893698545731149780021976230397430000000000), ⟨(895412217/2000000000), (458193999/1000000000)⟩, ⟨(15203204032443/100000000000000), (16440458878119/25000000000000)⟩⟩,
   [⟨⟨(233/840), (39/140)⟩, [strip233Cell8, strip233Cell9]⟩]⟩

theorem strip233Box2_checked : strip233Box2.check 17 = true := by decide +kernel

def strip233Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip233Box0, strip233Box0_checked⟩,
   ⟨strip233Box1, strip233Box1_checked⟩,
   ⟨strip233Box2, strip233Box2_checked⟩]

end Sharp.Seventeen.CountPlacement
