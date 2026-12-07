module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2898 : ProjectionRecord :=
  ⟨.defect,
    [⟨(25861/40000), (17490103/10000000), (8381397/5000000)⟩],
    .empty⟩

theorem checked2898 : row2898.check Seed.band06.val.rho (Seed.band06.val.signs[15]'(by decide +kernel)) 0 := by decide +kernel

def row2899 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3210789/5000000), (8625959/5000000), (16984759/10000000)⟩],
    .empty⟩

theorem checked2899 : row2899.check Seed.band06.val.rho (Seed.band06.val.signs[15]'(by decide +kernel)) 1 := by decide +kernel

def row2900 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3222897/5000000), (8441671/5000000), (1722287/1000000)⟩],
    .empty⟩

theorem checked2900 : row2900.check Seed.band06.val.rho (Seed.band06.val.signs[15]'(by decide +kernel)) 2 := by decide +kernel

def row2901 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1632447/2500000), (4114391/2500000), (17374163/10000000)⟩],
    .empty⟩

theorem checked2901 : row2901.check Seed.band06.val.rho (Seed.band06.val.signs[15]'(by decide +kernel)) 3 := by decide +kernel

def row2902 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1327423/2000000), (16057613/10000000), (1752081/1000000)⟩],
    .empty⟩

theorem checked2902 : row2902.check Seed.band06.val.rho (Seed.band06.val.signs[15]'(by decide +kernel)) 4 := by decide +kernel

def row2903 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1340509/2000000), (1562291/1000000), (17604361/10000000)⟩],
    .empty⟩

theorem checked2903 : row2903.check Seed.band06.val.rho (Seed.band06.val.signs[15]'(by decide +kernel)) 5 := by decide +kernel

def row2904 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1689331/2500000), (3036929/2000000), (4413857/2500000)⟩],
    .empty⟩

theorem checked2904 : row2904.check Seed.band06.val.rho (Seed.band06.val.signs[15]'(by decide +kernel)) 6 := by decide +kernel

def row2905 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1700207/2500000), (737403/500000), (17675019/10000000)⟩],
    .empty⟩

theorem checked2905 : row2905.check Seed.band06.val.rho (Seed.band06.val.signs[15]'(by decide +kernel)) 7 := by decide +kernel

def row2906 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3450907/5000000), (7215477/5000000), (17801439/10000000)⟩],
    .empty⟩

theorem checked2906 : row2906.check Seed.band06.val.rho (Seed.band06.val.signs[15]'(by decide +kernel)) 8 := by decide +kernel

def row2907 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3509463/5000000), (14204881/10000000), (3608593/2000000)⟩],
    .empty⟩

theorem checked2907 : row2907.check Seed.band06.val.rho (Seed.band06.val.signs[15]'(by decide +kernel)) 9 := by decide +kernel

def row2908 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1773219/2500000), (13933583/10000000), (182271/100000)⟩,
     ⟨(1929777/5000000), (7270259/10000000), (619103/625000)⟩],
    .empty⟩

theorem checked2908 : row2908.check Seed.band06.val.rho (Seed.band06.val.signs[15]'(by decide +kernel)) 10 := by decide +kernel

def row2909 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3593607/5000000), (13679823/10000000), (1840879/1000000)⟩,
     ⟨(3889313/10000000), (1416239/2000000), (9890363/10000000)⟩],
    .empty⟩

theorem checked2909 : row2909.check Seed.band06.val.rho (Seed.band06.val.signs[15]'(by decide +kernel)) 11 := by decide +kernel

def row2910 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(7215051/10000000), (1670833/1250000), (3702797/2000000)⟩],
    .empty⟩

theorem checked2910 : row2910.check Seed.band06.val.rho (Seed.band06.val.signs[15]'(by decide +kernel)) 12 := by decide +kernel

def row2911 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(7168867/10000000), (6549157/5000000), (18360007/10000000)⟩],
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

end Sharp.Step15.Projection
