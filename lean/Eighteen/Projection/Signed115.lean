module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1610 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1072117/2500000), (15951923/10000000), (5845583/5000000)⟩],
    .empty⟩

theorem checked1610 : row1610.check Seed.band03.val.rho (Seed.band03.val.signs[19]'(by decide +kernel)) 0 := by decide +kernel

def row1611 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2152883/5000000), (7946567/5000000), (2373637/2000000)⟩],
    .empty⟩

theorem checked1611 : row1611.check Seed.band03.val.rho (Seed.band03.val.signs[19]'(by decide +kernel)) 1 := by decide +kernel

def row1612 : ProjectionRecord :=
  ⟨.defect,
    [⟨(536439/1250000), (7894449/5000000), (3026797/2500000)⟩],
    .empty⟩

theorem checked1612 : row1612.check Seed.band03.val.rho (Seed.band03.val.signs[19]'(by decide +kernel)) 2 := by decide +kernel

def row1613 : ProjectionRecord :=
  ⟨.defect,
    [⟨(860639/2000000), (15722121/10000000), (6190667/5000000)⟩],
    .empty⟩

theorem checked1613 : row1613.check Seed.band03.val.rho (Seed.band03.val.signs[19]'(by decide +kernel)) 3 := by decide +kernel

def row1614 : ProjectionRecord :=
  ⟨.defect,
    [⟨(428639/1000000), (15614351/10000000), (3152689/2500000)⟩,
     ⟨(2683153/10000000), (8539103/10000000), (3877017/5000000)⟩],
    .empty⟩

theorem checked1614 : row1614.check Seed.band03.val.rho (Seed.band03.val.signs[19]'(by decide +kernel)) 4 := by decide +kernel

def row1615 : ProjectionRecord :=
  ⟨.defect,
    [⟨(213401/500000), (484369/312500), (6419041/5000000)⟩,
     ⟨(67067/250000), (336983/400000), (7952463/10000000)⟩],
    .empty⟩

theorem checked1615 : row1615.check Seed.band03.val.rho (Seed.band03.val.signs[19]'(by decide +kernel)) 5 := by decide +kernel

def row1616 : ProjectionRecord :=
  ⟨.defect,
    [⟨(853303/2000000), (7701027/5000000), (13084139/10000000)⟩,
     ⟨(167659/625000), (8309907/10000000), (2035533/2500000)⟩],
    .empty⟩

theorem checked1616 : row1616.check Seed.band03.val.rho (Seed.band03.val.signs[19]'(by decide +kernel)) 6 := by decide +kernel

def row1617 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4245331/10000000), (3054877/2000000), (1661913/1250000)⟩,
     ⟨(2684419/10000000), (4095627/5000000), (8258463/10000000)⟩],
    .empty⟩

theorem checked1617 : row1617.check Seed.band03.val.rho (Seed.band03.val.signs[19]'(by decide +kernel)) 7 := by decide +kernel

def row1618 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4222909/10000000), (7570159/5000000), (13496609/10000000)⟩,
     ⟨(2718807/10000000), (4035413/5000000), (4185203/5000000)⟩],
    .empty⟩

theorem checked1618 : row1618.check Seed.band03.val.rho (Seed.band03.val.signs[19]'(by decide +kernel)) 8 := by decide +kernel

def row1619 : ProjectionRecord :=
  ⟨.defect,
    [⟨(524921/1250000), (14999991/10000000), (1368779/1000000)⟩,
     ⟨(2749447/10000000), (7948811/10000000), (8453477/10000000)⟩],
    .empty⟩

theorem checked1619 : row1619.check Seed.band03.val.rho (Seed.band03.val.signs[19]'(by decide +kernel)) 9 := by decide +kernel

def row1620 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4174833/10000000), (3713387/2500000), (216697/156250)⟩,
     ⟨(553757/2000000), (1956349/2500000), (8463757/10000000)⟩],
    .empty⟩

theorem checked1620 : row1620.check Seed.band03.val.rho (Seed.band03.val.signs[19]'(by decide +kernel)) 10 := by decide +kernel

def row1621 : ProjectionRecord :=
  ⟨.live,
    [⟨(4167929/10000000), (14725111/10000000), (7031643/5000000)⟩,
     ⟨(2787433/10000000), (7702679/10000000), (4235509/5000000)⟩,
     ⟨(109823/400000), (7507337/10000000), (8140679/10000000)⟩,
     ⟨(548887/2000000), (3750399/5000000), (4065313/5000000)⟩,
     ⟨(686101/2500000), (1875153/2500000), (4065173/5000000)⟩,
     ⟨(2744403/10000000), (7500607/10000000), (4065169/5000000)⟩,
     ⟨(2744403/10000000), (7500607/10000000), (4065169/5000000)⟩,
     ⟨(2744403/10000000), (7500607/10000000), (4065169/5000000)⟩],
    .live ⟨⟨(5328724589147394079/11559288917500000000), (2076854776117535307/4390207124687500000)⟩, ⟨(4623715567/4992219678), (14048662799/13312585808)⟩, ⟨(2744403/10000000), (7500607/10000000), (4065169/5000000)⟩⟩⟩

theorem checked1621 : row1621.check Seed.band03.val.rho (Seed.band03.val.signs[19]'(by decide +kernel)) 11 := by decide +kernel

def row1622 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(4141801/10000000), (1456699/1000000), (3555653/2500000)⟩,
     ⟨(1402087/5000000), (7577003/10000000), (8467353/10000000)⟩],
    .empty⟩

theorem checked1622 : row1622.check Seed.band03.val.rho (Seed.band03.val.signs[19]'(by decide +kernel)) 12 := by decide +kernel

def row1623 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(823017/2000000), (7201621/5000000), (7145809/5000000)⟩,
     ⟨(2799093/10000000), (7450487/10000000), (4164493/5000000)⟩],
    .empty⟩

theorem checked1623 : row1623.check Seed.band03.val.rho (Seed.band03.val.signs[19]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed115 : SignedCertificate Seed.band03.val.rho
    (Seed.band03.val.signs[19]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row1610, checked1610⟩
  | ⟨1, _⟩ => ⟨row1611, checked1611⟩
  | ⟨2, _⟩ => ⟨row1612, checked1612⟩
  | ⟨3, _⟩ => ⟨row1613, checked1613⟩
  | ⟨4, _⟩ => ⟨row1614, checked1614⟩
  | ⟨5, _⟩ => ⟨row1615, checked1615⟩
  | ⟨6, _⟩ => ⟨row1616, checked1616⟩
  | ⟨7, _⟩ => ⟨row1617, checked1617⟩
  | ⟨8, _⟩ => ⟨row1618, checked1618⟩
  | ⟨9, _⟩ => ⟨row1619, checked1619⟩
  | ⟨10, _⟩ => ⟨row1620, checked1620⟩
  | ⟨11, _⟩ => ⟨row1621, checked1621⟩
  | ⟨12, _⟩ => ⟨row1622, checked1622⟩
  | ⟨13, _⟩ => ⟨row1623, checked1623⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Eighteen.Projection
