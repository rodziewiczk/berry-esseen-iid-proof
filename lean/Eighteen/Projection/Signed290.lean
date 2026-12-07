module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row4060 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9303459/5000000), (4632049/2500000), (41165253/10000000)⟩],
    .empty⟩

theorem checked4060 : row4060.check Seed.band09.val.rho (Seed.band09.val.signs[2]'(by decide +kernel)) 0 := by decide +kernel

def row4061 : ProjectionRecord :=
  ⟨.defect,
    [⟨(18474713/10000000), (3653979/2000000), (40729823/10000000)⟩],
    .empty⟩

theorem checked4061 : row4061.check Seed.band09.val.rho (Seed.band09.val.signs[2]'(by decide +kernel)) 1 := by decide +kernel

def row4062 : ProjectionRecord :=
  ⟨.defect,
    [⟨(18362381/10000000), (1799411/1000000), (2519157/625000)⟩],
    .empty⟩

theorem checked4062 : row4062.check Seed.band09.val.rho (Seed.band09.val.signs[2]'(by decide +kernel)) 2 := by decide +kernel

def row4063 : ProjectionRecord :=
  ⟨.defect,
    [⟨(18245009/10000000), (1108021/625000), (9969589/2500000)⟩],
    .empty⟩

theorem checked4063 : row4063.check Seed.band09.val.rho (Seed.band09.val.signs[2]'(by decide +kernel)) 3 := by decide +kernel

def row4064 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1812107/1000000), (1746287/1000000), (39444419/10000000)⟩],
    .empty⟩

theorem checked4064 : row4064.check Seed.band09.val.rho (Seed.band09.val.signs[2]'(by decide +kernel)) 4 := by decide +kernel

def row4065 : ProjectionRecord :=
  ⟨.defect,
    [⟨(17989227/10000000), (8598259/5000000), (19501947/5000000)⟩],
    .empty⟩

theorem checked4065 : row4065.check Seed.band09.val.rho (Seed.band09.val.signs[2]'(by decide +kernel)) 5 := by decide +kernel

def row4066 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2231599/1250000), (16932001/10000000), (38559119/10000000)⟩],
    .empty⟩

theorem checked4066 : row4066.check Seed.band09.val.rho (Seed.band09.val.signs[2]'(by decide +kernel)) 6 := by decide +kernel

def row4067 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4421019/2500000), (166461/100000), (38091417/10000000)⟩],
    .empty⟩

theorem checked4067 : row4067.check Seed.band09.val.rho (Seed.band09.val.signs[2]'(by decide +kernel)) 7 := by decide +kernel

def row4068 : ProjectionRecord :=
  ⟨.defect,
    [⟨(17536233/10000000), (16383219/10000000), (60219/16000)⟩],
    .empty⟩

theorem checked4068 : row4068.check Seed.band09.val.rho (Seed.band09.val.signs[2]'(by decide +kernel)) 8 := by decide +kernel

def row4069 : ProjectionRecord :=
  ⟨.defect,
    [⟨(17357317/10000000), (321999/200000), (18580181/5000000)⟩],
    .empty⟩

theorem checked4069 : row4069.check Seed.band09.val.rho (Seed.band09.val.signs[2]'(by decide +kernel)) 9 := by decide +kernel

def row4070 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1074867/625000), (15838191/10000000), (18348077/5000000)⟩],
    .empty⟩

theorem checked4070 : row4070.check Seed.band09.val.rho (Seed.band09.val.signs[2]'(by decide +kernel)) 10 := by decide +kernel

def row4071 : ProjectionRecord :=
  ⟨.defect,
    [⟨(17034551/10000000), (15578397/10000000), (36228489/10000000)⟩],
    .empty⟩

theorem checked4071 : row4071.check Seed.band09.val.rho (Seed.band09.val.signs[2]'(by decide +kernel)) 11 := by decide +kernel

def row4072 : ProjectionRecord :=
  ⟨.defect,
    [⟨(16647169/10000000), (7649811/5000000), (7076453/2000000)⟩],
    .empty⟩

theorem checked4072 : row4072.check Seed.band09.val.rho (Seed.band09.val.signs[2]'(by decide +kernel)) 12 := by decide +kernel

def row4073 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2026617/1250000), (752123/500000), (17207549/5000000)⟩],
    .empty⟩

theorem checked4073 : row4073.check Seed.band09.val.rho (Seed.band09.val.signs[2]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed290 : SignedCertificate Seed.band09.val.rho
    (Seed.band09.val.signs[2]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row4060, checked4060⟩
  | ⟨1, _⟩ => ⟨row4061, checked4061⟩
  | ⟨2, _⟩ => ⟨row4062, checked4062⟩
  | ⟨3, _⟩ => ⟨row4063, checked4063⟩
  | ⟨4, _⟩ => ⟨row4064, checked4064⟩
  | ⟨5, _⟩ => ⟨row4065, checked4065⟩
  | ⟨6, _⟩ => ⟨row4066, checked4066⟩
  | ⟨7, _⟩ => ⟨row4067, checked4067⟩
  | ⟨8, _⟩ => ⟨row4068, checked4068⟩
  | ⟨9, _⟩ => ⟨row4069, checked4069⟩
  | ⟨10, _⟩ => ⟨row4070, checked4070⟩
  | ⟨11, _⟩ => ⟨row4071, checked4071⟩
  | ⟨12, _⟩ => ⟨row4072, checked4072⟩
  | ⟨13, _⟩ => ⟨row4073, checked4073⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Eighteen.Projection
