module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2898 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2946861/5000000), (17316793/10000000), (2073297/1250000)⟩],
    .empty⟩

theorem checked2898 : row2898.check Seed.band06.val.rho (Seed.band06.val.signs[15]'(by decide +kernel)) 0 := by decide +kernel

def row2899 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5852811/10000000), (42699/25000), (1681129/1000000)⟩],
    .empty⟩

theorem checked2899 : row2899.check Seed.band06.val.rho (Seed.band06.val.signs[15]'(by decide +kernel)) 1 := by decide +kernel

def row2900 : ProjectionRecord :=
  ⟨.defect,
    [⟨(734203/1250000), (16707657/10000000), (426217/250000)⟩],
    .empty⟩

theorem checked2900 : row2900.check Seed.band06.val.rho (Seed.band06.val.signs[15]'(by decide +kernel)) 2 := by decide +kernel

def row2901 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2976153/5000000), (16282001/10000000), (860133/500000)⟩],
    .empty⟩

theorem checked2901 : row2901.check Seed.band06.val.rho (Seed.band06.val.signs[15]'(by decide +kernel)) 3 := by decide +kernel

def row2902 : ProjectionRecord :=
  ⟨.defect,
    [⟨(302591/500000), (15881507/10000000), (4337803/2500000)⟩],
    .empty⟩

theorem checked2902 : row2902.check Seed.band06.val.rho (Seed.band06.val.signs[15]'(by decide +kernel)) 4 := by decide +kernel

def row2903 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6113119/10000000), (1544683/1000000), (1743713/1000000)⟩],
    .empty⟩

theorem checked2903 : row2903.check Seed.band06.val.rho (Seed.band06.val.signs[15]'(by decide +kernel)) 5 := by decide +kernel

def row2904 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6164449/10000000), (7504273/5000000), (17490403/10000000)⟩],
    .empty⟩

theorem checked2904 : row2904.check Seed.band06.val.rho (Seed.band06.val.signs[15]'(by decide +kernel)) 6 := by decide +kernel

def row2905 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6205229/10000000), (14571923/10000000), (17512039/10000000)⟩],
    .empty⟩

theorem checked2905 : row2905.check Seed.band06.val.rho (Seed.band06.val.signs[15]'(by decide +kernel)) 7 := by decide +kernel

def row2906 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1259901/2000000), (3563687/2500000), (3528053/2000000)⟩],
    .empty⟩

theorem checked2906 : row2906.check Seed.band06.val.rho (Seed.band06.val.signs[15]'(by decide +kernel)) 8 := by decide +kernel

def row2907 : ProjectionRecord :=
  ⟨.defect,
    [⟨(801113/1250000), (14027893/10000000), (4470733/2500000)⟩],
    .empty⟩

theorem checked2907 : row2907.check Seed.band06.val.rho (Seed.band06.val.signs[15]'(by decide +kernel)) 9 := by decide +kernel

def row2908 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6478917/10000000), (13756391/10000000), (9034347/5000000)⟩],
    .empty⟩

theorem checked2908 : row2908.check Seed.band06.val.rho (Seed.band06.val.signs[15]'(by decide +kernel)) 10 := by decide +kernel

def row2909 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3283511/5000000), (13503131/10000000), (4562821/2500000)⟩],
    .empty⟩

theorem checked2909 : row2909.check Seed.band06.val.rho (Seed.band06.val.signs[15]'(by decide +kernel)) 11 := by decide +kernel

def row2910 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(6596977/10000000), (6599007/5000000), (18360491/10000000)⟩],
    .empty⟩

theorem checked2910 : row2910.check Seed.band06.val.rho (Seed.band06.val.signs[15]'(by decide +kernel)) 12 := by decide +kernel

def row2911 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(6553633/10000000), (2585809/2000000), (18205981/10000000)⟩],
    .empty⟩

theorem checked2911 : row2911.check Seed.band06.val.rho (Seed.band06.val.signs[15]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed207 : SignedCertificate Seed.band06.val.rho
    (Seed.band06.val.signs[15]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row2898, checked2898⟩
  | ⟨1, _⟩ => ⟨row2899, checked2899⟩
  | ⟨2, _⟩ => ⟨row2900, checked2900⟩
  | ⟨3, _⟩ => ⟨row2901, checked2901⟩
  | ⟨4, _⟩ => ⟨row2902, checked2902⟩
  | ⟨5, _⟩ => ⟨row2903, checked2903⟩
  | ⟨6, _⟩ => ⟨row2904, checked2904⟩
  | ⟨7, _⟩ => ⟨row2905, checked2905⟩
  | ⟨8, _⟩ => ⟨row2906, checked2906⟩
  | ⟨9, _⟩ => ⟨row2907, checked2907⟩
  | ⟨10, _⟩ => ⟨row2908, checked2908⟩
  | ⟨11, _⟩ => ⟨row2909, checked2909⟩
  | ⟨12, _⟩ => ⟨row2910, checked2910⟩
  | ⟨13, _⟩ => ⟨row2911, checked2911⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step16.Projection
