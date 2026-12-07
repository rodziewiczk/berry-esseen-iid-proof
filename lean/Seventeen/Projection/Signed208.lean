module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2912 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5457189/10000000), (1724219/1000000), (3096261/2000000)⟩],
    .empty⟩

theorem checked2912 : row2912.check Seed.band06.val.rho (Seed.band06.val.signs[16]'(by decide +kernel)) 0 := by decide +kernel

def row2913 : ProjectionRecord :=
  ⟨.defect,
    [⟨(271207/500000), (17027737/10000000), (15740279/10000000)⟩],
    .empty⟩

theorem checked2913 : row2913.check Seed.band06.val.rho (Seed.band06.val.signs[16]'(by decide +kernel)) 1 := by decide +kernel

def row2914 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5355309/10000000), (16646399/10000000), (15992069/10000000)⟩],
    .empty⟩

theorem checked2914 : row2914.check Seed.band06.val.rho (Seed.band06.val.signs[16]'(by decide +kernel)) 2 := by decide +kernel

def row2915 : ProjectionRecord :=
  ⟨.defect,
    [⟨(42363/80000), (3254411/2000000), (16222331/10000000)⟩],
    .empty⟩

theorem checked2915 : row2915.check Seed.band06.val.rho (Seed.band06.val.signs[16]'(by decide +kernel)) 3 := by decide +kernel

def row2916 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2661751/5000000), (15852829/10000000), (4094779/2500000)⟩],
    .empty⟩

theorem checked2916 : row2916.check Seed.band06.val.rho (Seed.band06.val.signs[16]'(by decide +kernel)) 4 := by decide +kernel

def row2917 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5412143/10000000), (772879/500000), (16530999/10000000)⟩],
    .empty⟩

theorem checked2917 : row2917.check Seed.band06.val.rho (Seed.band06.val.signs[16]'(by decide +kernel)) 5 := by decide +kernel

def row2918 : ProjectionRecord :=
  ⟨.defect,
    [⟨(171029/312500), (3008843/2000000), (16629511/10000000)⟩],
    .empty⟩

theorem checked2918 : row2918.check Seed.band06.val.rho (Seed.band06.val.signs[16]'(by decide +kernel)) 6 := by decide +kernel

def row2919 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5589517/10000000), (369677/250000), (8439489/5000000)⟩],
    .empty⟩

theorem checked2919 : row2919.check Seed.band06.val.rho (Seed.band06.val.signs[16]'(by decide +kernel)) 7 := by decide +kernel

def row2920 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5707727/10000000), (3644611/2500000), (17179801/10000000)⟩],
    .empty⟩

theorem checked2920 : row2920.check Seed.band06.val.rho (Seed.band06.val.signs[16]'(by decide +kernel)) 8 := by decide +kernel

def row2921 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1163547/2000000), (14354389/10000000), (698059/400000)⟩],
    .empty⟩

theorem checked2921 : row2921.check Seed.band06.val.rho (Seed.band06.val.signs[16]'(by decide +kernel)) 9 := by decide +kernel

def row2922 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2959387/5000000), (441111/312500), (17693529/10000000)⟩],
    .empty⟩

theorem checked2922 : row2922.check Seed.band06.val.rho (Seed.band06.val.signs[16]'(by decide +kernel)) 10 := by decide +kernel

def row2923 : ProjectionRecord :=
  ⟨.defect,
    [⟨(93909/156250), (3465657/2500000), (8952791/5000000)⟩],
    .empty⟩

theorem checked2923 : row2923.check Seed.band06.val.rho (Seed.band06.val.signs[16]'(by decide +kernel)) 11 := by decide +kernel

def row2924 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(1522843/2500000), (13596371/10000000), (4521833/2500000)⟩],
    .empty⟩

theorem checked2924 : row2924.check Seed.band06.val.rho (Seed.band06.val.signs[16]'(by decide +kernel)) 12 := by decide +kernel

def row2925 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(3040571/5000000), (6648507/5000000), (2257851/1250000)⟩],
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

end Sharp.Seventeen.Projection
