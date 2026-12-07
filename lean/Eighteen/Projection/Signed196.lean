module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2744 : ProjectionRecord :=
  ⟨.defect,
    [⟨(480503/400000), (17475313/10000000), (15913873/5000000)⟩],
    .empty⟩

theorem checked2744 : row2744.check Seed.band06.val.rho (Seed.band06.val.signs[4]'(by decide +kernel)) 0 := by decide +kernel

def row2745 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11978673/10000000), (8609891/5000000), (31591521/10000000)⟩],
    .empty⟩

theorem checked2745 : row2745.check Seed.band06.val.rho (Seed.band06.val.signs[4]'(by decide +kernel)) 1 := by decide +kernel

def row2746 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11961433/10000000), (16942533/10000000), (15681967/5000000)⟩],
    .empty⟩

theorem checked2746 : row2746.check Seed.band06.val.rho (Seed.band06.val.signs[4]'(by decide +kernel)) 2 := by decide +kernel

def row2747 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2382089/2000000), (16637257/10000000), (31102653/10000000)⟩],
    .empty⟩

theorem checked2747 : row2747.check Seed.band06.val.rho (Seed.band06.val.signs[4]'(by decide +kernel)) 3 := by decide +kernel

def row2748 : ProjectionRecord :=
  ⟨.defect,
    [⟨(37059/31250), (127647/78125), (30836009/10000000)⟩],
    .empty⟩

theorem checked2748 : row2748.check Seed.band06.val.rho (Seed.band06.val.signs[4]'(by decide +kernel)) 4 := by decide +kernel

def row2749 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1180059/1000000), (1604077/1000000), (15279537/5000000)⟩],
    .empty⟩

theorem checked2749 : row2749.check Seed.band06.val.rho (Seed.band06.val.signs[4]'(by decide +kernel)) 5 := by decide +kernel

def row2750 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1172147/1000000), (7869807/5000000), (15130161/5000000)⟩],
    .empty⟩

theorem checked2750 : row2750.check Seed.band06.val.rho (Seed.band06.val.signs[4]'(by decide +kernel)) 6 := by decide +kernel

def row2751 : ProjectionRecord :=
  ⟨.defect,
    [⟨(728233/625000), (7727691/5000000), (14982597/5000000)⟩],
    .empty⟩

theorem checked2751 : row2751.check Seed.band06.val.rho (Seed.band06.val.signs[4]'(by decide +kernel)) 7 := by decide +kernel

def row2752 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2890407/2500000), (15157677/10000000), (29649101/10000000)⟩],
    .empty⟩

theorem checked2752 : row2752.check Seed.band06.val.rho (Seed.band06.val.signs[4]'(by decide +kernel)) 8 := by decide +kernel

def row2753 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1148051/1000000), (14875627/10000000), (5867327/2000000)⟩],
    .empty⟩

theorem checked2753 : row2753.check Seed.band06.val.rho (Seed.band06.val.signs[4]'(by decide +kernel)) 9 := by decide +kernel

def row2754 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11393953/10000000), (14594831/10000000), (29015961/10000000)⟩],
    .empty⟩

theorem checked2754 : row2754.check Seed.band06.val.rho (Seed.band06.val.signs[4]'(by decide +kernel)) 10 := by decide +kernel

def row2755 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11288781/10000000), (14302259/10000000), (14338161/5000000)⟩],
    .empty⟩

theorem checked2755 : row2755.check Seed.band06.val.rho (Seed.band06.val.signs[4]'(by decide +kernel)) 11 := by decide +kernel

def row2756 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11144739/10000000), (876523/625000), (28232079/10000000)⟩],
    .empty⟩

theorem checked2756 : row2756.check Seed.band06.val.rho (Seed.band06.val.signs[4]'(by decide +kernel)) 12 := by decide +kernel

def row2757 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1356653/1250000), (13736207/10000000), (27465321/10000000)⟩],
    .empty⟩

theorem checked2757 : row2757.check Seed.band06.val.rho (Seed.band06.val.signs[4]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed196 : SignedCertificate Seed.band06.val.rho
    (Seed.band06.val.signs[4]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row2744, checked2744⟩
  | ⟨1, _⟩ => ⟨row2745, checked2745⟩
  | ⟨2, _⟩ => ⟨row2746, checked2746⟩
  | ⟨3, _⟩ => ⟨row2747, checked2747⟩
  | ⟨4, _⟩ => ⟨row2748, checked2748⟩
  | ⟨5, _⟩ => ⟨row2749, checked2749⟩
  | ⟨6, _⟩ => ⟨row2750, checked2750⟩
  | ⟨7, _⟩ => ⟨row2751, checked2751⟩
  | ⟨8, _⟩ => ⟨row2752, checked2752⟩
  | ⟨9, _⟩ => ⟨row2753, checked2753⟩
  | ⟨10, _⟩ => ⟨row2754, checked2754⟩
  | ⟨11, _⟩ => ⟨row2755, checked2755⟩
  | ⟨12, _⟩ => ⟨row2756, checked2756⟩
  | ⟨13, _⟩ => ⟨row2757, checked2757⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Eighteen.Projection
