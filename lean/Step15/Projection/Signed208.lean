module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2912 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6558987/10000000), (353917/200000), (1017/640)⟩],
    .empty⟩

theorem checked2912 : row2912.check Seed.band06.val.rho (Seed.band06.val.signs[16]'(by decide +kernel)) 0 := by decide +kernel

def row2913 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6545629/10000000), (17487653/10000000), (1616661/1000000)⟩],
    .empty⟩

theorem checked2913 : row2913.check Seed.band06.val.rho (Seed.band06.val.signs[16]'(by decide +kernel)) 1 := by decide +kernel

def row2914 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3244289/5000000), (17115881/10000000), (16429687/10000000)⟩],
    .empty⟩

theorem checked2914 : row2914.check Seed.band06.val.rho (Seed.band06.val.signs[16]'(by decide +kernel)) 2 := by decide +kernel

def row2915 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6374041/10000000), (8344167/5000000), (518967/312500)⟩],
    .empty⟩

theorem checked2915 : row2915.check Seed.band06.val.rho (Seed.band06.val.signs[16]'(by decide +kernel)) 3 := by decide +kernel

def row2916 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3209757/5000000), (4071591/2500000), (8390507/5000000)⟩],
    .empty⟩

theorem checked2916 : row2916.check Seed.band06.val.rho (Seed.band06.val.signs[16]'(by decide +kernel)) 4 := by decide +kernel

def row2917 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3244073/5000000), (7925257/5000000), (16892769/10000000)⟩],
    .empty⟩

theorem checked2917 : row2917.check Seed.band06.val.rho (Seed.band06.val.signs[16]'(by decide +kernel)) 5 := by decide +kernel

def row2918 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6600279/10000000), (1933569/1250000), (17020573/10000000)⟩],
    .empty⟩

theorem checked2918 : row2918.check Seed.band06.val.rho (Seed.band06.val.signs[16]'(by decide +kernel)) 6 := by decide +kernel

def row2919 : ProjectionRecord :=
  ⟨.defect,
    [⟨(269249/400000), (3040477/2000000), (4314937/2500000)⟩],
    .empty⟩

theorem checked2919 : row2919.check Seed.band06.val.rho (Seed.band06.val.signs[16]'(by decide +kernel)) 7 := by decide +kernel

def row2920 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6863959/10000000), (7493329/5000000), (17551807/10000000)⟩],
    .empty⟩

theorem checked2920 : row2920.check Seed.band06.val.rho (Seed.band06.val.signs[16]'(by decide +kernel)) 8 := by decide +kernel

def row2921 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6987331/10000000), (7378057/5000000), (8907603/5000000)⟩,
     ⟨(3863607/10000000), (383087/500000), (2466163/2500000)⟩],
    .empty⟩

theorem checked2921 : row2921.check Seed.band06.val.rho (Seed.band06.val.signs[16]'(by decide +kernel)) 9 := by decide +kernel

def row2922 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7055289/10000000), (361711/250000), (18010639/10000000)⟩,
     ⟨(3898229/10000000), (3735027/5000000), (394483/400000)⟩],
    .empty⟩

theorem checked2922 : row2922.check Seed.band06.val.rho (Seed.band06.val.signs[16]'(by decide +kernel)) 10 := by decide +kernel

def row2923 : ProjectionRecord :=
  ⟨.defect,
    [⟨(715751/1000000), (7104993/5000000), (1821573/1000000)⟩,
     ⟨(1964273/5000000), (7278899/10000000), (984853/1000000)⟩],
    .empty⟩

theorem checked2923 : row2923.check Seed.band06.val.rho (Seed.band06.val.signs[16]'(by decide +kernel)) 11 := by decide +kernel

def row2924 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7248163/10000000), (13938741/10000000), (18391007/10000000)⟩,
     ⟨(1976093/5000000), (7084659/10000000), (4907213/5000000)⟩],
    .empty⟩

theorem checked2924 : row2924.check Seed.band06.val.rho (Seed.band06.val.signs[16]'(by decide +kernel)) 12 := by decide +kernel

def row2925 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(3617693/5000000), (3406117/2500000), (29387/16000)⟩],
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

end Sharp.Step15.Projection
