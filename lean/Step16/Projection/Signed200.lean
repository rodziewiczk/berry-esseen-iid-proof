module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2800 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2134563/2000000), (18286757/10000000), (6599713/2500000)⟩],
    .empty⟩

theorem checked2800 : row2800.check Seed.band06.val.rho (Seed.band06.val.signs[8]'(by decide +kernel)) 0 := by decide +kernel

def row2801 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10688281/10000000), (8952653/5000000), (5256219/2000000)⟩],
    .empty⟩

theorem checked2801 : row2801.check Seed.band06.val.rho (Seed.band06.val.signs[8]'(by decide +kernel)) 1 := by decide +kernel

def row2802 : ProjectionRecord :=
  ⟨.defect,
    [⟨(428877/400000), (4379147/2500000), (3270343/1250000)⟩],
    .empty⟩

theorem checked2802 : row2802.check Seed.band06.val.rho (Seed.band06.val.signs[8]'(by decide +kernel)) 2 := by decide +kernel

def row2803 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10710059/10000000), (17095491/10000000), (25993131/10000000)⟩],
    .empty⟩

theorem checked2803 : row2803.check Seed.band06.val.rho (Seed.band06.val.signs[8]'(by decide +kernel)) 3 := by decide +kernel

def row2804 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10718851/10000000), (3341047/2000000), (5165313/2000000)⟩],
    .empty⟩

theorem checked2804 : row2804.check Seed.band06.val.rho (Seed.band06.val.signs[8]'(by decide +kernel)) 4 := by decide +kernel

def row2805 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10686207/10000000), (16287319/10000000), (3201781/1250000)⟩],
    .empty⟩

theorem checked2805 : row2805.check Seed.band06.val.rho (Seed.band06.val.signs[8]'(by decide +kernel)) 5 := by decide +kernel

def row2806 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10623631/10000000), (3170597/2000000), (25366463/10000000)⟩],
    .empty⟩

theorem checked2806 : row2806.check Seed.band06.val.rho (Seed.band06.val.signs[8]'(by decide +kernel)) 6 := by decide +kernel

def row2807 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5284157/5000000), (3087513/2000000), (6278331/2500000)⟩],
    .empty⟩

theorem checked2807 : row2807.check Seed.band06.val.rho (Seed.band06.val.signs[8]'(by decide +kernel)) 7 := by decide +kernel

def row2808 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10501339/10000000), (939359/625000), (24840519/10000000)⟩],
    .empty⟩

theorem checked2808 : row2808.check Seed.band06.val.rho (Seed.band06.val.signs[8]'(by decide +kernel)) 8 := by decide +kernel

def row2809 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10403899/10000000), (7307377/5000000), (12266993/5000000)⟩],
    .empty⟩

theorem checked2809 : row2809.check Seed.band06.val.rho (Seed.band06.val.signs[8]'(by decide +kernel)) 9 := by decide +kernel

def row2810 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10314439/10000000), (14218513/10000000), (24224323/10000000)⟩],
    .empty⟩

theorem checked2810 : row2810.check Seed.band06.val.rho (Seed.band06.val.signs[8]'(by decide +kernel)) 10 := by decide +kernel

def row2811 : ProjectionRecord :=
  ⟨.defect,
    [⟨(407859/400000), (6903987/5000000), (11941779/5000000)⟩],
    .empty⟩

theorem checked2811 : row2811.check Seed.band06.val.rho (Seed.band06.val.signs[8]'(by decide +kernel)) 11 := by decide +kernel

def row2812 : ProjectionRecord :=
  ⟨.defect,
    [⟨(251503/250000), (3348079/2500000), (11760013/5000000)⟩],
    .empty⟩

theorem checked2812 : row2812.check Seed.band06.val.rho (Seed.band06.val.signs[8]'(by decide +kernel)) 12 := by decide +kernel

def row2813 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4866931/5000000), (12987907/10000000), (2841279/1250000)⟩],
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

end Sharp.Step16.Projection
