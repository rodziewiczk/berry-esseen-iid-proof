module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1050 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3894933/10000000), (2852311/2000000), (15600423/10000000)⟩],
    .empty⟩

theorem checked1050 : row1050.check Seed.band02.val.rho (Seed.band02.val.signs[11]'(by decide +kernel)) 0 := by decide +kernel

def row1051 : ProjectionRecord :=
  ⟨.defect,
    [⟨(977683/2500000), (14126827/10000000), (391067/250000)⟩],
    .empty⟩

theorem checked1051 : row1051.check Seed.band02.val.rho (Seed.band02.val.signs[11]'(by decide +kernel)) 1 := by decide +kernel

def row1052 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3924927/10000000), (108658/78125), (15676203/10000000)⟩],
    .empty⟩

theorem checked1052 : row1052.check Seed.band02.val.rho (Seed.band02.val.signs[11]'(by decide +kernel)) 2 := by decide +kernel

def row1053 : ProjectionRecord :=
  ⟨.defect,
    [⟨(24609/62500), (6844563/5000000), (15701087/10000000)⟩],
    .empty⟩

theorem checked1053 : row1053.check Seed.band02.val.rho (Seed.band02.val.signs[11]'(by decide +kernel)) 3 := by decide +kernel

def row1054 : ProjectionRecord :=
  ⟨.defect,
    [⟨(789641/2000000), (2693923/2000000), (3929359/2500000)⟩],
    .empty⟩

theorem checked1054 : row1054.check Seed.band02.val.rho (Seed.band02.val.signs[11]'(by decide +kernel)) 4 := by decide +kernel

def row1055 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3957161/10000000), (3312443/2500000), (15725357/10000000)⟩],
    .empty⟩

theorem checked1055 : row1055.check Seed.band02.val.rho (Seed.band02.val.signs[11]'(by decide +kernel)) 5 := by decide +kernel

def row1056 : ProjectionRecord :=
  ⟨.defect,
    [⟨(123883/312500), (13029679/10000000), (15724963/10000000)⟩],
    .empty⟩

theorem checked1056 : row1056.check Seed.band02.val.rho (Seed.band02.val.signs[11]'(by decide +kernel)) 6 := by decide +kernel

def row1057 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1984721/5000000), (12809419/10000000), (15716371/10000000)⟩],
    .empty⟩

theorem checked1057 : row1057.check Seed.band02.val.rho (Seed.band02.val.signs[11]'(by decide +kernel)) 7 := by decide +kernel

def row1058 : ProjectionRecord :=
  ⟨.defect,
    [⟨(789743/2000000), (6276307/5000000), (15666423/10000000)⟩],
    .empty⟩

theorem checked1058 : row1058.check Seed.band02.val.rho (Seed.band02.val.signs[11]'(by decide +kernel)) 8 := by decide +kernel

def row1059 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1974989/5000000), (6166099/5000000), (15641929/10000000)⟩],
    .empty⟩

theorem checked1059 : row1059.check Seed.band02.val.rho (Seed.band02.val.signs[11]'(by decide +kernel)) 9 := by decide +kernel

def row1060 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3949237/10000000), (12119411/10000000), (3121919/2000000)⟩],
    .empty⟩

theorem checked1060 : row1060.check Seed.band02.val.rho (Seed.band02.val.signs[11]'(by decide +kernel)) 10 := by decide +kernel

def row1061 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3946473/10000000), (148857/125000), (15569549/10000000)⟩],
    .empty⟩

theorem checked1061 : row1061.check Seed.band02.val.rho (Seed.band02.val.signs[11]'(by decide +kernel)) 11 := by decide +kernel

def row1062 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3924487/10000000), (364767/312500), (1937291/1250000)⟩],
    .empty⟩

theorem checked1062 : row1062.check Seed.band02.val.rho (Seed.band02.val.signs[11]'(by decide +kernel)) 12 := by decide +kernel

def row1063 : ProjectionRecord :=
  ⟨.defect,
    [⟨(777203/2000000), (5730983/5000000), (1914183/1250000)⟩],
    .empty⟩

theorem checked1063 : row1063.check Seed.band02.val.rho (Seed.band02.val.signs[11]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed075 : SignedCertificate Seed.band02.val.rho
    (Seed.band02.val.signs[11]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row1050, checked1050⟩
  | ⟨1, _⟩ => ⟨row1051, checked1051⟩
  | ⟨2, _⟩ => ⟨row1052, checked1052⟩
  | ⟨3, _⟩ => ⟨row1053, checked1053⟩
  | ⟨4, _⟩ => ⟨row1054, checked1054⟩
  | ⟨5, _⟩ => ⟨row1055, checked1055⟩
  | ⟨6, _⟩ => ⟨row1056, checked1056⟩
  | ⟨7, _⟩ => ⟨row1057, checked1057⟩
  | ⟨8, _⟩ => ⟨row1058, checked1058⟩
  | ⟨9, _⟩ => ⟨row1059, checked1059⟩
  | ⟨10, _⟩ => ⟨row1060, checked1060⟩
  | ⟨11, _⟩ => ⟨row1061, checked1061⟩
  | ⟨12, _⟩ => ⟨row1062, checked1062⟩
  | ⟨13, _⟩ => ⟨row1063, checked1063⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Eighteen.Projection
