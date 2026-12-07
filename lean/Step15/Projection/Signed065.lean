module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row910 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1840073/2000000), (7148867/5000000), (12400203/5000000)⟩],
    .empty⟩

theorem checked910 : row910.check Seed.band02.val.rho (Seed.band02.val.signs[1]'(by decide +kernel)) 0 := by decide +kernel

def row911 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9198679/10000000), (14279761/10000000), (990463/400000)⟩],
    .empty⟩

theorem checked911 : row911.check Seed.band02.val.rho (Seed.band02.val.signs[1]'(by decide +kernel)) 1 := by decide +kernel

def row912 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9162133/10000000), (14223633/10000000), (24690213/10000000)⟩],
    .empty⟩

theorem checked912 : row912.check Seed.band02.val.rho (Seed.band02.val.signs[1]'(by decide +kernel)) 2 := by decide +kernel

def row913 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1831909/2000000), (14163899/10000000), (3081179/1250000)⟩],
    .empty⟩

theorem checked913 : row913.check Seed.band02.val.rho (Seed.band02.val.signs[1]'(by decide +kernel)) 3 := by decide +kernel

def row914 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2289127/2500000), (7044601/5000000), (12303833/5000000)⟩],
    .empty⟩

theorem checked914 : row914.check Seed.band02.val.rho (Seed.band02.val.signs[1]'(by decide +kernel)) 4 := by decide +kernel

def row915 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4576511/5000000), (14014613/10000000), (6141231/2500000)⟩],
    .empty⟩

theorem checked915 : row915.check Seed.band02.val.rho (Seed.band02.val.signs[1]'(by decide +kernel)) 5 := by decide +kernel

def row916 : ProjectionRecord :=
  ⟨.defect,
    [⟨(285909/312500), (1742627/1250000), (4904243/2000000)⟩],
    .empty⟩

theorem checked916 : row916.check Seed.band02.val.rho (Seed.band02.val.signs[1]'(by decide +kernel)) 6 := by decide +kernel

def row917 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9144709/10000000), (13869721/10000000), (6119137/2500000)⟩],
    .empty⟩

theorem checked917 : row917.check Seed.band02.val.rho (Seed.band02.val.signs[1]'(by decide +kernel)) 7 := by decide +kernel

def row918 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4557551/5000000), (13772927/10000000), (24408353/10000000)⟩],
    .empty⟩

theorem checked918 : row918.check Seed.band02.val.rho (Seed.band02.val.signs[1]'(by decide +kernel)) 8 := by decide +kernel

def row919 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1821967/2000000), (13701839/10000000), (1218091/500000)⟩],
    .empty⟩

theorem checked919 : row919.check Seed.band02.val.rho (Seed.band02.val.signs[1]'(by decide +kernel)) 9 := by decide +kernel

def row920 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4552063/5000000), (3407711/2500000), (1519647/625000)⟩],
    .empty⟩

theorem checked920 : row920.check Seed.band02.val.rho (Seed.band02.val.signs[1]'(by decide +kernel)) 10 := by decide +kernel

def row921 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2269161/2500000), (6779973/5000000), (2420899/1000000)⟩],
    .empty⟩

theorem checked921 : row921.check Seed.band02.val.rho (Seed.band02.val.signs[1]'(by decide +kernel)) 11 := by decide +kernel

def row922 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4517409/5000000), (6744573/5000000), (12032679/5000000)⟩],
    .empty⟩

theorem checked922 : row922.check Seed.band02.val.rho (Seed.band02.val.signs[1]'(by decide +kernel)) 12 := by decide +kernel

def row923 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4484063/5000000), (1674147/1250000), (1194923/500000)⟩],
    .empty⟩

theorem checked923 : row923.check Seed.band02.val.rho (Seed.band02.val.signs[1]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed065 : SignedCertificate Seed.band02.val.rho
    (Seed.band02.val.signs[1]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row910, checked910⟩
  | ⟨1, _⟩ => ⟨row911, checked911⟩
  | ⟨2, _⟩ => ⟨row912, checked912⟩
  | ⟨3, _⟩ => ⟨row913, checked913⟩
  | ⟨4, _⟩ => ⟨row914, checked914⟩
  | ⟨5, _⟩ => ⟨row915, checked915⟩
  | ⟨6, _⟩ => ⟨row916, checked916⟩
  | ⟨7, _⟩ => ⟨row917, checked917⟩
  | ⟨8, _⟩ => ⟨row918, checked918⟩
  | ⟨9, _⟩ => ⟨row919, checked919⟩
  | ⟨10, _⟩ => ⟨row920, checked920⟩
  | ⟨11, _⟩ => ⟨row921, checked921⟩
  | ⟨12, _⟩ => ⟨row922, checked922⟩
  | ⟨13, _⟩ => ⟨row923, checked923⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step15.Projection
