module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2912 : ProjectionRecord :=
  ⟨.defect,
    [⟨(126191/250000), (17112721/10000000), (3835711/2500000)⟩],
    .empty⟩

theorem checked2912 : row2912.check Seed.band06.val.rho (Seed.band06.val.signs[16]'(by decide +kernel)) 0 := by decide +kernel

def row2913 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5018057/10000000), (2113193/1250000), (779637/500000)⟩],
    .empty⟩

theorem checked2913 : row2913.check Seed.band06.val.rho (Seed.band06.val.signs[16]'(by decide +kernel)) 1 := by decide +kernel

def row2914 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4951451/10000000), (16522543/10000000), (7916727/5000000)⟩],
    .empty⟩

theorem checked2914 : row2914.check Seed.band06.val.rho (Seed.band06.val.signs[16]'(by decide +kernel)) 2 := by decide +kernel

def row2915 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2443921/5000000), (8070143/5000000), (1604589/1000000)⟩],
    .empty⟩

theorem checked2915 : row2915.check Seed.band06.val.rho (Seed.band06.val.signs[16]'(by decide +kernel)) 3 := by decide +kernel

def row2916 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2449957/5000000), (3930169/2500000), (3238393/2000000)⟩],
    .empty⟩

theorem checked2916 : row2916.check Seed.band06.val.rho (Seed.band06.val.signs[16]'(by decide +kernel)) 4 := by decide +kernel

def row2917 : ProjectionRecord :=
  ⟨.defect,
    [⟨(995517/2000000), (766179/500000), (16331279/10000000)⟩],
    .empty⟩

theorem checked2917 : row2917.check Seed.band06.val.rho (Seed.band06.val.signs[16]'(by decide +kernel)) 5 := by decide +kernel

def row2918 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1006029/2000000), (596393/400000), (16418163/10000000)⟩],
    .empty⟩

theorem checked2918 : row2918.check Seed.band06.val.rho (Seed.band06.val.signs[16]'(by decide +kernel)) 6 := by decide +kernel

def row2919 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2567327/5000000), (14652127/10000000), (3330903/2000000)⟩],
    .empty⟩

theorem checked2919 : row2919.check Seed.band06.val.rho (Seed.band06.val.signs[16]'(by decide +kernel)) 7 := by decide +kernel

def row2920 : ProjectionRecord :=
  ⟨.defect,
    [⟨(163757/312500), (2888517/2000000), (8470287/5000000)⟩],
    .empty⟩

theorem checked2920 : row2920.check Seed.band06.val.rho (Seed.band06.val.signs[16]'(by decide +kernel)) 8 := by decide +kernel

def row2921 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5337741/10000000), (2843527/2000000), (4299179/2500000)⟩],
    .empty⟩

theorem checked2921 : row2921.check Seed.band06.val.rho (Seed.band06.val.signs[16]'(by decide +kernel)) 9 := by decide +kernel

def row2922 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5426519/10000000), (559117/400000), (17422497/10000000)⟩],
    .empty⟩

theorem checked2922 : row2922.check Seed.band06.val.rho (Seed.band06.val.signs[16]'(by decide +kernel)) 10 := by decide +kernel

def row2923 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5482587/10000000), (13696071/10000000), (8796281/5000000)⟩],
    .empty⟩

theorem checked2923 : row2923.check Seed.band06.val.rho (Seed.band06.val.signs[16]'(by decide +kernel)) 11 := by decide +kernel

def row2924 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2776103/5000000), (13432911/10000000), (3551361/2000000)⟩],
    .empty⟩

theorem checked2924 : row2924.check Seed.band06.val.rho (Seed.band06.val.signs[16]'(by decide +kernel)) 12 := by decide +kernel

def row2925 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(1383161/2500000), (13131929/10000000), (4426663/2500000)⟩],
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

end Sharp.Eighteen.Projection
