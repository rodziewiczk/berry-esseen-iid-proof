module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row910 : ProjectionRecord :=
  ⟨.defect,
    [⟨(295911/400000), (13968863/10000000), (24510081/10000000)⟩],
    .empty⟩

theorem checked910 : row910.check Seed.band02.val.rho (Seed.band02.val.signs[1]'(by decide +kernel)) 0 := by decide +kernel

def row911 : ProjectionRecord :=
  ⟨.defect,
    [⟨(924573/1250000), (1395283/1000000), (24472693/10000000)⟩],
    .empty⟩

theorem checked911 : row911.check Seed.band02.val.rho (Seed.band02.val.signs[1]'(by decide +kernel)) 1 := by decide +kernel

def row912 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7372277/10000000), (1738413/1250000), (4881773/2000000)⟩],
    .empty⟩

theorem checked912 : row912.check Seed.band02.val.rho (Seed.band02.val.signs[1]'(by decide +kernel)) 2 := by decide +kernel

def row913 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7370333/10000000), (3462921/2500000), (974779/400000)⟩],
    .empty⟩

theorem checked913 : row913.check Seed.band02.val.rho (Seed.band02.val.signs[1]'(by decide +kernel)) 3 := by decide +kernel

def row914 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3684007/5000000), (3445389/2500000), (24329079/10000000)⟩],
    .empty⟩

theorem checked914 : row914.check Seed.band02.val.rho (Seed.band02.val.signs[1]'(by decide +kernel)) 4 := by decide +kernel

def row915 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7365321/10000000), (3427873/2500000), (12143843/5000000)⟩],
    .empty⟩

theorem checked915 : row915.check Seed.band02.val.rho (Seed.band02.val.signs[1]'(by decide +kernel)) 5 := by decide +kernel

def row916 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3681127/5000000), (6820747/5000000), (3030663/1250000)⟩],
    .empty⟩

theorem checked916 : row916.check Seed.band02.val.rho (Seed.band02.val.signs[1]'(by decide +kernel)) 6 := by decide +kernel

def row917 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3670969/5000000), (6775099/5000000), (12091587/5000000)⟩],
    .empty⟩

theorem checked917 : row917.check Seed.band02.val.rho (Seed.band02.val.signs[1]'(by decide +kernel)) 7 := by decide +kernel

def row918 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7338127/10000000), (6740181/5000000), (1508679/625000)⟩],
    .empty⟩

theorem checked918 : row918.check Seed.band02.val.rho (Seed.band02.val.signs[1]'(by decide +kernel)) 8 := by decide +kernel

def row919 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3666973/5000000), (67053/50000), (24093591/10000000)⟩],
    .empty⟩

theorem checked919 : row919.check Seed.band02.val.rho (Seed.band02.val.signs[1]'(by decide +kernel)) 9 := by decide +kernel

def row920 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7329397/10000000), (2668183/2000000), (24047363/10000000)⟩],
    .empty⟩

theorem checked920 : row920.check Seed.band02.val.rho (Seed.band02.val.signs[1]'(by decide +kernel)) 10 := by decide +kernel

def row921 : ProjectionRecord :=
  ⟨.defect,
    [⟨(730571/1000000), (13271309/10000000), (1496213/625000)⟩],
    .empty⟩

theorem checked921 : row921.check Seed.band02.val.rho (Seed.band02.val.signs[1]'(by decide +kernel)) 11 := by decide +kernel

def row922 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3627437/5000000), (2636137/2000000), (23779149/10000000)⟩],
    .empty⟩

theorem checked922 : row922.check Seed.band02.val.rho (Seed.band02.val.signs[1]'(by decide +kernel)) 12 := by decide +kernel

def row923 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1805123/2500000), (3277817/2500000), (4727307/2000000)⟩],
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

end Sharp.Eighteen.Projection
