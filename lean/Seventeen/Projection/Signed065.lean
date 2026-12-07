module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row910 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3956719/5000000), (14067971/10000000), (1537387/625000)⟩],
    .empty⟩

theorem checked910 : row910.check Seed.band02.val.rho (Seed.band02.val.signs[1]'(by decide +kernel)) 0 := by decide +kernel

def row911 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7911893/10000000), (14050351/10000000), (24559697/10000000)⟩],
    .empty⟩

theorem checked911 : row911.check Seed.band02.val.rho (Seed.band02.val.signs[1]'(by decide +kernel)) 1 := by decide +kernel

def row912 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7884111/10000000), (13999611/10000000), (4898609/2000000)⟩],
    .empty⟩

theorem checked912 : row912.check Seed.band02.val.rho (Seed.band02.val.signs[1]'(by decide +kernel)) 2 := by decide +kernel

def row913 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7881773/10000000), (111529/80000), (3056573/1250000)⟩],
    .empty⟩

theorem checked913 : row913.check Seed.band02.val.rho (Seed.band02.val.signs[1]'(by decide +kernel)) 3 := by decide +kernel

def row914 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12311/15625), (13869913/10000000), (12205567/5000000)⟩],
    .empty⟩

theorem checked914 : row914.check Seed.band02.val.rho (Seed.band02.val.signs[1]'(by decide +kernel)) 4 := by decide +kernel

def row915 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7875913/10000000), (107803/78125), (380761/156250)⟩],
    .empty⟩

theorem checked915 : row915.check Seed.band02.val.rho (Seed.band02.val.signs[1]'(by decide +kernel)) 5 := by decide +kernel

def row916 : ProjectionRecord :=
  ⟨.defect,
    [⟨(984049/1250000), (686387/500000), (12162651/5000000)⟩],
    .empty⟩

theorem checked916 : row916.check Seed.band02.val.rho (Seed.band02.val.signs[1]'(by decide +kernel)) 6 := by decide +kernel

def row917 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7868481/10000000), (6828393/5000000), (12140469/5000000)⟩],
    .empty⟩

theorem checked917 : row917.check Seed.band02.val.rho (Seed.band02.val.signs[1]'(by decide +kernel)) 7 := by decide +kernel

def row918 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1569043/2000000), (13563397/10000000), (24215813/10000000)⟩],
    .empty⟩

theorem checked918 : row918.check Seed.band02.val.rho (Seed.band02.val.signs[1]'(by decide +kernel)) 8 := by decide +kernel

def row919 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7840523/10000000), (13492649/10000000), (24169571/10000000)⟩],
    .empty⟩

theorem checked919 : row919.check Seed.band02.val.rho (Seed.band02.val.signs[1]'(by decide +kernel)) 9 := by decide +kernel

def row920 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1958861/2500000), (13421997/10000000), (24122391/10000000)⟩],
    .empty⟩

theorem checked920 : row920.check Seed.band02.val.rho (Seed.band02.val.signs[1]'(by decide +kernel)) 10 := by decide +kernel

def row921 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7811227/10000000), (13351443/10000000), (3002139/1250000)⟩],
    .empty⟩

theorem checked921 : row921.check Seed.band02.val.rho (Seed.band02.val.signs[1]'(by decide +kernel)) 11 := by decide +kernel

def row922 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1554881/2000000), (13280989/10000000), (23873429/10000000)⟩],
    .empty⟩

theorem checked922 : row922.check Seed.band02.val.rho (Seed.band02.val.signs[1]'(by decide +kernel)) 12 := by decide +kernel

def row923 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7718521/10000000), (3297099/2500000), (23709223/10000000)⟩],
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

end Sharp.Seventeen.Projection
