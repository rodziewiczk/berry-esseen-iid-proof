module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2912 : ProjectionRecord :=
  ⟨.defect,
    [⟨(747941/1250000), (8763969/5000000), (15715043/10000000)⟩],
    .empty⟩

theorem checked2912 : row2912.check Seed.band06.val.rho (Seed.band06.val.signs[16]'(by decide +kernel)) 0 := by decide +kernel

def row2913 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1492201/2500000), (17318827/10000000), (15992069/10000000)⟩],
    .empty⟩

theorem checked2913 : row2913.check Seed.band06.val.rho (Seed.band06.val.signs[16]'(by decide +kernel)) 1 := by decide +kernel

def row2914 : ProjectionRecord :=
  ⟨.defect,
    [⟨(738919/1250000), (8471837/5000000), (16254443/10000000)⟩],
    .empty⟩

theorem checked2914 : row2914.check Seed.band06.val.rho (Seed.band06.val.signs[16]'(by decide +kernel)) 2 := by decide +kernel

def row2915 : ProjectionRecord :=
  ⟨.defect,
    [⟨(725527/1250000), (8258089/5000000), (657377/400000)⟩],
    .empty⟩

theorem checked2915 : row2915.check Seed.band06.val.rho (Seed.band06.val.signs[16]'(by decide +kernel)) 3 := by decide +kernel

def row2916 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2924057/5000000), (8056799/5000000), (16610463/10000000)⟩],
    .empty⟩

theorem checked2916 : row2916.check Seed.band06.val.rho (Seed.band06.val.signs[16]'(by decide +kernel)) 4 := by decide +kernel

def row2917 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5912437/10000000), (7838851/5000000), (16724649/10000000)⟩],
    .empty⟩

theorem checked2917 : row2917.check Seed.band06.val.rho (Seed.band06.val.signs[16]'(by decide +kernel)) 5 := by decide +kernel

def row2918 : ProjectionRecord :=
  ⟨.defect,
    [⟨(600821/1000000), (7643493/5000000), (16846367/10000000)⟩],
    .empty⟩

theorem checked2918 : row2918.check Seed.band06.val.rho (Seed.band06.val.signs[16]'(by decide +kernel)) 6 := by decide +kernel

def row2919 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6130521/10000000), (7510231/5000000), (17087509/10000000)⟩],
    .empty⟩

theorem checked2919 : row2919.check Seed.band06.val.rho (Seed.band06.val.signs[16]'(by decide +kernel)) 7 := by decide +kernel

def row2920 : ProjectionRecord :=
  ⟨.defect,
    [⟨(781819/1250000), (7401941/5000000), (17381011/10000000)⟩],
    .empty⟩

theorem checked2920 : row2920.check Seed.band06.val.rho (Seed.band06.val.signs[16]'(by decide +kernel)) 8 := by decide +kernel

def row2921 : ProjectionRecord :=
  ⟨.defect,
    [⟨(636983/1000000), (14572467/10000000), (551429/312500)⟩],
    .empty⟩

theorem checked2921 : row2921.check Seed.band06.val.rho (Seed.band06.val.signs[16]'(by decide +kernel)) 9 := by decide +kernel

def row2922 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6442471/10000000), (7146379/5000000), (8925223/5000000)⟩],
    .empty⟩

theorem checked2922 : row2922.check Seed.band06.val.rho (Seed.band06.val.signs[16]'(by decide +kernel)) 10 := by decide +kernel

def row2923 : ProjectionRecord :=
  ⟨.defect,
    [⟨(261519/400000), (14033463/10000000), (18056549/10000000)⟩,
     ⟨(3591569/10000000), (894767/1250000), (9654009/10000000)⟩],
    .empty⟩

theorem checked2923 : row2923.check Seed.band06.val.rho (Seed.band06.val.signs[16]'(by decide +kernel)) 11 := by decide +kernel

def row2924 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(827833/1250000), (1376139/1000000), (18232723/10000000)⟩],
    .empty⟩

theorem checked2924 : row2924.check Seed.band06.val.rho (Seed.band06.val.signs[16]'(by decide +kernel)) 12 := by decide +kernel

def row2925 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(330579/500000), (13450179/10000000), (18209359/10000000)⟩],
    .empty⟩

theorem checked2925 : row2925.check Seed.band06.val.rho (Seed.band06.val.signs[16]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed208 : SignedCertificate Seed.band06.val.rho
    (Seed.band06.val.signs[16]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row2912, checked2912⟩
  | ⟨1, _⟩ => ⟨row2913, checked2913⟩
  | ⟨2, _⟩ => ⟨row2914, checked2914⟩
  | ⟨3, _⟩ => ⟨row2915, checked2915⟩
  | ⟨4, _⟩ => ⟨row2916, checked2916⟩
  | ⟨5, _⟩ => ⟨row2917, checked2917⟩
  | ⟨6, _⟩ => ⟨row2918, checked2918⟩
  | ⟨7, _⟩ => ⟨row2919, checked2919⟩
  | ⟨8, _⟩ => ⟨row2920, checked2920⟩
  | ⟨9, _⟩ => ⟨row2921, checked2921⟩
  | ⟨10, _⟩ => ⟨row2922, checked2922⟩
  | ⟨11, _⟩ => ⟨row2923, checked2923⟩
  | ⟨12, _⟩ => ⟨row2924, checked2924⟩
  | ⟨13, _⟩ => ⟨row2925, checked2925⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step16.Projection
