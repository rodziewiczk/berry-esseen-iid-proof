module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row4256 : ProjectionRecord :=
  ⟨.defect,
    [⟨(170631/250000), (9623427/5000000), (9037533/5000000)⟩],
    .empty⟩

theorem checked4256 : row4256.check Seed.band09.val.rho (Seed.band09.val.signs[16]'(by decide +kernel)) 0 := by decide +kernel

def row4257 : ProjectionRecord :=
  ⟨.defect,
    [⟨(68169/100000), (18987599/10000000), (461959/250000)⟩],
    .empty⟩

theorem checked4257 : row4257.check Seed.band09.val.rho (Seed.band09.val.signs[16]'(by decide +kernel)) 1 := by decide +kernel

def row4258 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1702921/2500000), (1852517/1000000), (4712103/2500000)⟩],
    .empty⟩

theorem checked4258 : row4258.check Seed.band09.val.rho (Seed.band09.val.signs[16]'(by decide +kernel)) 2 := by decide +kernel

def row4259 : ProjectionRecord :=
  ⟨.defect,
    [⟨(872661/1250000), (9011971/5000000), (19130137/10000000)⟩],
    .empty⟩

theorem checked4259 : row4259.check Seed.band09.val.rho (Seed.band09.val.signs[16]'(by decide +kernel)) 3 := by decide +kernel

def row4260 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7109939/10000000), (17486759/10000000), (2416017/1250000)⟩],
    .empty⟩

theorem checked4260 : row4260.check Seed.band09.val.rho (Seed.band09.val.signs[16]'(by decide +kernel)) 4 := by decide +kernel

def row4261 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7251907/10000000), (3393953/2000000), (19496799/10000000)⟩],
    .empty⟩

theorem checked4261 : row4261.check Seed.band09.val.rho (Seed.band09.val.signs[16]'(by decide +kernel)) 5 := by decide +kernel

def row4262 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1475017/2000000), (3290591/2000000), (4902453/2500000)⟩],
    .empty⟩

theorem checked4262 : row4262.check Seed.band09.val.rho (Seed.band09.val.signs[16]'(by decide +kernel)) 6 := by decide +kernel

def row4263 : ProjectionRecord :=
  ⟨.defect,
    [⟨(943049/1250000), (16094077/10000000), (1987539/1000000)⟩],
    .empty⟩

theorem checked4263 : row4263.check Seed.band09.val.rho (Seed.band09.val.signs[16]'(by decide +kernel)) 7 := by decide +kernel

def row4264 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7719671/10000000), (7911543/5000000), (20250169/10000000)⟩],
    .empty⟩

theorem checked4264 : row4264.check Seed.band09.val.rho (Seed.band09.val.signs[16]'(by decide +kernel)) 8 := by decide +kernel

def row4265 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7876763/10000000), (3105307/2000000), (1028791/500000)⟩],
    .empty⟩

theorem checked4265 : row4265.check Seed.band09.val.rho (Seed.band09.val.signs[16]'(by decide +kernel)) 9 := by decide +kernel

def row4266 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8014153/10000000), (3041139/2000000), (20851617/10000000)⟩],
    .empty⟩

theorem checked4266 : row4266.check Seed.band09.val.rho (Seed.band09.val.signs[16]'(by decide +kernel)) 10 := by decide +kernel

def row4267 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8103097/10000000), (7420091/5000000), (21053889/10000000)⟩],
    .empty⟩

theorem checked4267 : row4267.check Seed.band09.val.rho (Seed.band09.val.signs[16]'(by decide +kernel)) 11 := by decide +kernel

def row4268 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(4098807/5000000), (14487383/10000000), (5307161/2500000)⟩],
    .empty⟩

theorem checked4268 : row4268.check Seed.band09.val.rho (Seed.band09.val.signs[16]'(by decide +kernel)) 12 := by decide +kernel

def row4269 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(8170253/10000000), (3521739/2500000), (21170503/10000000)⟩],
    .empty⟩

theorem checked4269 : row4269.check Seed.band09.val.rho (Seed.band09.val.signs[16]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed304 : SignedCertificate Seed.band09.val.rho
    (Seed.band09.val.signs[16]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row4256, checked4256⟩
  | ⟨1, _⟩ => ⟨row4257, checked4257⟩
  | ⟨2, _⟩ => ⟨row4258, checked4258⟩
  | ⟨3, _⟩ => ⟨row4259, checked4259⟩
  | ⟨4, _⟩ => ⟨row4260, checked4260⟩
  | ⟨5, _⟩ => ⟨row4261, checked4261⟩
  | ⟨6, _⟩ => ⟨row4262, checked4262⟩
  | ⟨7, _⟩ => ⟨row4263, checked4263⟩
  | ⟨8, _⟩ => ⟨row4264, checked4264⟩
  | ⟨9, _⟩ => ⟨row4265, checked4265⟩
  | ⟨10, _⟩ => ⟨row4266, checked4266⟩
  | ⟨11, _⟩ => ⟨row4267, checked4267⟩
  | ⟨12, _⟩ => ⟨row4268, checked4268⟩
  | ⟨13, _⟩ => ⟨row4269, checked4269⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Eighteen.Projection
