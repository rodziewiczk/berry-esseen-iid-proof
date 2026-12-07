module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row4060 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10660709/5000000), (9403523/5000000), (4139339/1000000)⟩],
    .empty⟩

theorem checked4060 : row4060.check Seed.band09.val.rho (Seed.band09.val.signs[2]'(by decide +kernel)) 0 := by decide +kernel

def row4061 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4240731/2000000), (1160187/625000), (10245263/2500000)⟩],
    .empty⟩

theorem checked4061 : row4061.check Seed.band09.val.rho (Seed.band09.val.signs[2]'(by decide +kernel)) 1 := by decide +kernel

def row4062 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2104487/1000000), (1825327/1000000), (101357/25000)⟩],
    .empty⟩

theorem checked4062 : row4062.check Seed.band09.val.rho (Seed.band09.val.signs[2]'(by decide +kernel)) 2 := by decide +kernel

def row4063 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10457889/5000000), (898781/500000), (5015161/1250000)⟩],
    .empty⟩

theorem checked4063 : row4063.check Seed.band09.val.rho (Seed.band09.val.signs[2]'(by decide +kernel)) 3 := by decide +kernel

def row4064 : ProjectionRecord :=
  ⟨.defect,
    [⟨(20779507/10000000), (17705907/10000000), (39694403/10000000)⟩],
    .empty⟩

theorem checked4064 : row4064.check Seed.band09.val.rho (Seed.band09.val.signs[2]'(by decide +kernel)) 4 := by decide +kernel

def row4065 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2063349/1000000), (17434603/10000000), (39260703/10000000)⟩],
    .empty⟩

theorem checked4065 : row4065.check Seed.band09.val.rho (Seed.band09.val.signs[2]'(by decide +kernel)) 5 := by decide +kernel

def row4066 : ProjectionRecord :=
  ⟨.defect,
    [⟨(64011/31250), (858297/500000), (7764747/2000000)⟩],
    .empty⟩

theorem checked4066 : row4066.check Seed.band09.val.rho (Seed.band09.val.signs[2]'(by decide +kernel)) 6 := by decide +kernel

def row4067 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5073103/2500000), (4218139/2500000), (38361387/10000000)⟩],
    .empty⟩

theorem checked4067 : row4067.check Seed.band09.val.rho (Seed.band09.val.signs[2]'(by decide +kernel)) 7 := by decide +kernel

def row4068 : ProjectionRecord :=
  ⟨.defect,
    [⟨(20129921/10000000), (16605657/10000000), (37915357/10000000)⟩],
    .empty⟩

theorem checked4068 : row4068.check Seed.band09.val.rho (Seed.band09.val.signs[2]'(by decide +kernel)) 8 := by decide +kernel

def row4069 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1247443/625000), (3267593/2000000), (2341477/625000)⟩],
    .empty⟩

theorem checked4069 : row4069.check Seed.band09.val.rho (Seed.band09.val.signs[2]'(by decide +kernel)) 9 := by decide +kernel

def row4070 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3950327/2000000), (3209783/2000000), (18494707/5000000)⟩],
    .empty⟩

theorem checked4070 : row4070.check Seed.band09.val.rho (Seed.band09.val.signs[2]'(by decide +kernel)) 10 := by decide +kernel

def row4071 : ProjectionRecord :=
  ⟨.defect,
    [⟨(19572017/10000000), (986579/625000), (18265581/5000000)⟩],
    .empty⟩

theorem checked4071 : row4071.check Seed.band09.val.rho (Seed.band09.val.signs[2]'(by decide +kernel)) 11 := by decide +kernel

def row4072 : ProjectionRecord :=
  ⟨.defect,
    [⟨(149547/78125), (7749483/5000000), (8926631/2500000)⟩],
    .empty⟩

theorem checked4072 : row4072.check Seed.band09.val.rho (Seed.band09.val.signs[2]'(by decide +kernel)) 12 := by decide +kernel

def row4073 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9330153/5000000), (952421/625000), (34758231/10000000)⟩],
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

end Sharp.Step16.Projection
