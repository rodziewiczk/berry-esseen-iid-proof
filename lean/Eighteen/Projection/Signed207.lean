module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2898 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4890663/10000000), (16718609/10000000), (8040281/5000000)⟩],
    .empty⟩

theorem checked2898 : row2898.check Seed.band06.val.rho (Seed.band06.val.signs[15]'(by decide +kernel)) 0 := by decide +kernel

def row2899 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2473671/5000000), (8389177/5000000), (2041277/1250000)⟩],
    .empty⟩

theorem checked2899 : row2899.check Seed.band06.val.rho (Seed.band06.val.signs[15]'(by decide +kernel)) 1 := by decide +kernel

def row2900 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2439621/5000000), (8178969/5000000), (8258669/5000000)⟩],
    .empty⟩

theorem checked2900 : row2900.check Seed.band06.val.rho (Seed.band06.val.signs[15]'(by decide +kernel)) 2 := by decide +kernel

def row2901 : ProjectionRecord :=
  ⟨.defect,
    [⟨(198639/400000), (249333/156250), (16693791/10000000)⟩],
    .empty⟩

theorem checked2901 : row2901.check Seed.band06.val.rho (Seed.band06.val.signs[15]'(by decide +kernel)) 3 := by decide +kernel

def row2902 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2512067/5000000), (15526397/10000000), (8405083/5000000)⟩],
    .empty⟩

theorem checked2902 : row2902.check Seed.band06.val.rho (Seed.band06.val.signs[15]'(by decide +kernel)) 4 := by decide +kernel

def row2903 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2537043/5000000), (7545577/5000000), (16892407/10000000)⟩],
    .empty⟩

theorem checked2903 : row2903.check Seed.band06.val.rho (Seed.band06.val.signs[15]'(by decide +kernel)) 5 := by decide +kernel

def row2904 : ProjectionRecord :=
  ⟨.defect,
    [⟨(255757/500000), (14652209/10000000), (1694133/1000000)⟩],
    .empty⟩

theorem checked2904 : row2904.check Seed.band06.val.rho (Seed.band06.val.signs[15]'(by decide +kernel)) 6 := by decide +kernel

def row2905 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2573397/5000000), (14214879/10000000), (423949/250000)⟩],
    .empty⟩

theorem checked2905 : row2905.check Seed.band06.val.rho (Seed.band06.val.signs[15]'(by decide +kernel)) 7 := by decide +kernel

def row2906 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1306303/2500000), (13897529/10000000), (4269921/2500000)⟩],
    .empty⟩

theorem checked2906 : row2906.check Seed.band06.val.rho (Seed.band06.val.signs[15]'(by decide +kernel)) 8 := by decide +kernel

def row2907 : ProjectionRecord :=
  ⟨.defect,
    [⟨(664537/1250000), (13669169/10000000), (4327903/2500000)⟩],
    .empty⟩

theorem checked2907 : row2907.check Seed.band06.val.rho (Seed.band06.val.signs[15]'(by decide +kernel)) 9 := by decide +kernel

def row2908 : ProjectionRecord :=
  ⟨.defect,
    [⟨(168691/312500), (13430841/10000000), (8756369/5000000)⟩],
    .empty⟩

theorem checked2908 : row2908.check Seed.band06.val.rho (Seed.band06.val.signs[15]'(by decide +kernel)) 10 := by decide +kernel

def row2909 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1089789/2000000), (6579787/5000000), (17660031/10000000)⟩],
    .empty⟩

theorem checked2909 : row2909.check Seed.band06.val.rho (Seed.band06.val.signs[15]'(by decide +kernel)) 11 := by decide +kernel

def row2910 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5489241/10000000), (12875429/10000000), (3555179/2000000)⟩],
    .empty⟩

theorem checked2910 : row2910.check Seed.band06.val.rho (Seed.band06.val.signs[15]'(by decide +kernel)) 12 := by decide +kernel

def row2911 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1078327/2000000), (2521087/2000000), (4359439/2500000)⟩],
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

end Sharp.Eighteen.Projection
