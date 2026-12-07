module

public import Step15.Cover.Strip316

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip316Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(79/210), (5658847265142959/15000000000000000)⟩, ⟨(-1/2), 0⟩, strip316From0.certified 0 (by decide +kernel)⟩

def strip316Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(79/210), (317/840)⟩, ⟨0, (1/2)⟩, strip316From0.certified 1 (by decide +kernel)⟩

def strip316Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(79/210), (317/840)⟩, ⟨(1/4), (1/2)⟩, strip316From0.certified 2 (by decide +kernel)⟩

def strip316Cell3 : CountRectangle :=
  ⟨3, 6, ⟨(79/210), (317/840)⟩, ⟨(-1/2), 0⟩, strip316From0.certified 3 (by decide +kernel)⟩

def strip316Cell4 : CountRectangle :=
  ⟨4, 6, ⟨(79/210), (317/840)⟩, ⟨(-1/2), 0⟩, strip316From0.certified 4 (by decide +kernel)⟩

def strip316Cell5 : CountRectangle :=
  ⟨5, 6, ⟨(79/210), (317/840)⟩, ⟨0, (1/2)⟩, strip316From0.certified 5 (by decide +kernel)⟩

def strip316Cell6 : CountRectangle :=
  ⟨6, 6, ⟨(79/210), (317/840)⟩, ⟨(-1/2), 0⟩, strip316From0.certified 6 (by decide +kernel)⟩

def strip316Cell7 : CountRectangle :=
  ⟨7, 6, ⟨(79/210), (317/840)⟩, ⟨0, (1/2)⟩, strip316From0.certified 7 (by decide +kernel)⟩

def strip316Box0 : CountCover :=
  ⟨⟨⟨(79/210), (317/840)⟩, ⟨(-134451/100000), (-38197/50000)⟩, (242/3125), (9439/10000), (277/800), (51131/100000), (242/3125), (7087/100000), (9185695146203/8400000000000), ⟨(302767961/625000000), (4900277909/10000000000)⟩, ⟨(-658847265142959/1000000000000000), (-11564827806317/31250000000000)⟩⟩,
   [⟨⟨(79/210), (5658847265142959/15000000000000000)⟩, [strip316Cell0, strip316Cell1]⟩,
    ⟨⟨(5658847265142959/15000000000000000), (317/840)⟩, [strip316Cell1]⟩]⟩

theorem strip316Box0_checked : strip316Box0.check 15 = true := by decide +kernel

def strip316Box1 : CountCover :=
  ⟨⟨⟨(79/210), (317/840)⟩, ⟨(-15279/20000), (20333/50000)⟩, (11899/100000), (2858/3125), (18941/50000), (27737/50000), (11899/100000), (339/3125), (9185695146203/8400000000000), ⟨(302767961/625000000), (492846057/1000000000)⟩, ⟨(-7530194904903/20000000000000), (10021038876981/50000000000000)⟩⟩,
   [⟨⟨(79/210), (317/840)⟩, [strip316Cell2, strip316Cell3]⟩]⟩

theorem strip316Box1_checked : strip316Box1.check 15 = true := by decide +kernel

def strip316Box2 : CountCover :=
  ⟨⟨⟨(79/210), (317/840)⟩, ⟨(8133/20000), (97901/100000)⟩, (6771/100000), (1901/2000), (16673/50000), (50191/100000), (6771/100000), (6239/100000), (9185695146203/8400000000000), ⟨(302767961/625000000), (4893654761/10000000000)⟩, ⟨(2462411826813/12500000000000), (479093694756661/1000000000000000)⟩⟩,
   [⟨⟨(79/210), (317/840)⟩, [strip316Cell4, strip316Cell5]⟩]⟩

theorem strip316Box2_checked : strip316Box2.check 15 = true := by decide +kernel

def strip316Box3 : CountCover :=
  ⟨⟨⟨(79/210), (317/840)⟩, ⟨(8133/20000), (78863/50000)⟩, (4289/25000), (88413/100000), (51749/100000), (36441/50000), (4289/25000), (16321/100000), (42083/32000), ⟨(302767961/625000000), (2481944311/5000000000)⟩, ⟨(2462411826813/12500000000000), (195733574198393/250000000000000)⟩⟩,
   [⟨⟨(79/210), (317/840)⟩, [strip316Cell6, strip316Cell7]⟩]⟩

theorem strip316Box3_checked : strip316Box3.check 15 = true := by decide +kernel

def strip316Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip316Box0, strip316Box0_checked⟩,
   ⟨strip316Box1, strip316Box1_checked⟩,
   ⟨strip316Box2, strip316Box2_checked⟩,
   ⟨strip316Box3, strip316Box3_checked⟩]

end Sharp.Step15.CountPlacement
