module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2800 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9894109/10000000), (1813851/1000000), (2626901/1000000)⟩],
    .empty⟩

theorem checked2800 : row2800.check Seed.band06.val.rho (Seed.band06.val.signs[8]'(by decide +kernel)) 0 := by decide +kernel

def row2801 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9910317/10000000), (3551901/2000000), (26154049/10000000)⟩],
    .empty⟩

theorem checked2801 : row2801.check Seed.band06.val.rho (Seed.band06.val.signs[8]'(by decide +kernel)) 1 := by decide +kernel

def row2802 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9941741/10000000), (17371499/10000000), (26036917/10000000)⟩],
    .empty⟩

theorem checked2802 : row2802.check Seed.band06.val.rho (Seed.band06.val.signs[8]'(by decide +kernel)) 2 := by decide +kernel

def row2803 : ProjectionRecord :=
  ⟨.defect,
    [⟨(310423/312500), (8477021/5000000), (1616937/625000)⟩],
    .empty⟩

theorem checked2803 : row2803.check Seed.band06.val.rho (Seed.band06.val.signs[8]'(by decide +kernel)) 3 := by decide +kernel

def row2804 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1988321/2000000), (16564483/10000000), (1028219/400000)⟩],
    .empty⟩

theorem checked2804 : row2804.check Seed.band06.val.rho (Seed.band06.val.signs[8]'(by decide +kernel)) 4 := by decide +kernel

def row2805 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9911679/10000000), (16147991/10000000), (6373701/2500000)⟩],
    .empty⟩

theorem checked2805 : row2805.check Seed.band06.val.rho (Seed.band06.val.signs[8]'(by decide +kernel)) 5 := by decide +kernel

def row2806 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2465149/2500000), (7860999/5000000), (25254391/10000000)⟩],
    .empty⟩

theorem checked2806 : row2806.check Seed.band06.val.rho (Seed.band06.val.signs[8]'(by decide +kernel)) 6 := by decide +kernel

def row2807 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9810163/10000000), (15308809/10000000), (5000679/2000000)⟩],
    .empty⟩

theorem checked2807 : row2807.check Seed.band06.val.rho (Seed.band06.val.signs[8]'(by decide +kernel)) 7 := by decide +kernel

def row2808 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9748767/10000000), (14907941/10000000), (24732649/10000000)⟩],
    .empty⟩

theorem checked2808 : row2808.check Seed.band06.val.rho (Seed.band06.val.signs[8]'(by decide +kernel)) 8 := by decide +kernel

def row2809 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2414833/2500000), (1811943/1250000), (610713/250000)⟩],
    .empty⟩

theorem checked2809 : row2809.check Seed.band06.val.rho (Seed.band06.val.signs[8]'(by decide +kernel)) 9 := by decide +kernel

def row2810 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4788399/5000000), (7050721/5000000), (12060381/5000000)⟩],
    .empty⟩

theorem checked2810 : row2810.check Seed.band06.val.rho (Seed.band06.val.signs[8]'(by decide +kernel)) 10 := by decide +kernel

def row2811 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4734059/5000000), (13693549/10000000), (237823/100000)⟩],
    .empty⟩

theorem checked2811 : row2811.check Seed.band06.val.rho (Seed.band06.val.signs[8]'(by decide +kernel)) 11 := by decide +kernel

def row2812 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9343119/10000000), (3320357/2500000), (11710889/5000000)⟩],
    .empty⟩

theorem checked2812 : row2812.check Seed.band06.val.rho (Seed.band06.val.signs[8]'(by decide +kernel)) 12 := by decide +kernel

def row2813 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4519401/5000000), (12879709/10000000), (22633327/10000000)⟩],
    .empty⟩

theorem checked2813 : row2813.check Seed.band06.val.rho (Seed.band06.val.signs[8]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed200 : SignedCertificate Seed.band06.val.rho
    (Seed.band06.val.signs[8]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row2800, checked2800⟩
  | ⟨1, _⟩ => ⟨row2801, checked2801⟩
  | ⟨2, _⟩ => ⟨row2802, checked2802⟩
  | ⟨3, _⟩ => ⟨row2803, checked2803⟩
  | ⟨4, _⟩ => ⟨row2804, checked2804⟩
  | ⟨5, _⟩ => ⟨row2805, checked2805⟩
  | ⟨6, _⟩ => ⟨row2806, checked2806⟩
  | ⟨7, _⟩ => ⟨row2807, checked2807⟩
  | ⟨8, _⟩ => ⟨row2808, checked2808⟩
  | ⟨9, _⟩ => ⟨row2809, checked2809⟩
  | ⟨10, _⟩ => ⟨row2810, checked2810⟩
  | ⟨11, _⟩ => ⟨row2811, checked2811⟩
  | ⟨12, _⟩ => ⟨row2812, checked2812⟩
  | ⟨13, _⟩ => ⟨row2813, checked2813⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Seventeen.Projection
