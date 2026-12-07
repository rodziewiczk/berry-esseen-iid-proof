module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row3136 : ProjectionRecord :=
  ⟨.defect,
    [⟨(18714307/10000000), (16491221/10000000), (39411293/10000000)⟩],
    .empty⟩

theorem checked3136 : row3136.check Seed.band07.val.rho (Seed.band07.val.signs[0]'(by decide +kernel)) 0 := by decide +kernel

def row3137 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3730481/2000000), (16443113/10000000), (3923893/1000000)⟩],
    .empty⟩

theorem checked3137 : row3137.check Seed.band07.val.rho (Seed.band07.val.signs[0]'(by decide +kernel)) 1 := by decide +kernel

def row3138 : ProjectionRecord :=
  ⟨.defect,
    [⟨(186167/100000), (8207637/5000000), (19541809/5000000)⟩],
    .empty⟩

theorem checked3138 : row3138.check Seed.band07.val.rho (Seed.band07.val.signs[0]'(by decide +kernel)) 2 := by decide +kernel

def row3139 : ProjectionRecord :=
  ⟨.defect,
    [⟨(18552847/10000000), (1630791/1000000), (38909341/10000000)⟩],
    .empty⟩

theorem checked3139 : row3139.check Seed.band07.val.rho (Seed.band07.val.signs[0]'(by decide +kernel)) 3 := by decide +kernel

def row3140 : ProjectionRecord :=
  ⟨.defect,
    [⟨(18514963/10000000), (16220161/10000000), (7750391/2000000)⟩],
    .empty⟩

theorem checked3140 : row3140.check Seed.band07.val.rho (Seed.band07.val.signs[0]'(by decide +kernel)) 4 := by decide +kernel

def row3141 : ProjectionRecord :=
  ⟨.defect,
    [⟨(921507/500000), (1609563/1000000), (38563209/10000000)⟩],
    .empty⟩

theorem checked3141 : row3141.check Seed.band07.val.rho (Seed.band07.val.signs[0]'(by decide +kernel)) 5 := by decide +kernel

def row3142 : ProjectionRecord :=
  ⟨.defect,
    [⟨(18390131/10000000), (8004029/5000000), (38403827/10000000)⟩],
    .empty⟩

theorem checked3142 : row3142.check Seed.band07.val.rho (Seed.band07.val.signs[0]'(by decide +kernel)) 6 := by decide +kernel

def row3143 : ProjectionRecord :=
  ⟨.defect,
    [⟨(18322529/10000000), (1589929/1000000), (9556477/2500000)⟩],
    .empty⟩

theorem checked3143 : row3143.check Seed.band07.val.rho (Seed.band07.val.signs[0]'(by decide +kernel)) 7 := by decide +kernel

def row3144 : ProjectionRecord :=
  ⟨.defect,
    [⟨(18280449/10000000), (395297/250000), (38064581/10000000)⟩],
    .empty⟩

theorem checked3144 : row3144.check Seed.band07.val.rho (Seed.band07.val.signs[0]'(by decide +kernel)) 8 := by decide +kernel

def row3145 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3638657/2000000), (15689377/10000000), (9468297/2500000)⟩],
    .empty⟩

theorem checked3145 : row3145.check Seed.band07.val.rho (Seed.band07.val.signs[0]'(by decide +kernel)) 9 := by decide +kernel

def row3146 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4533961/2500000), (3120437/2000000), (37686119/10000000)⟩],
    .empty⟩

theorem checked3146 : row3146.check Seed.band07.val.rho (Seed.band07.val.signs[0]'(by decide +kernel)) 10 := by decide +kernel

def row3147 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4494267/2500000), (3873587/2500000), (9336881/2500000)⟩],
    .empty⟩

theorem checked3147 : row3147.check Seed.band07.val.rho (Seed.band07.val.signs[0]'(by decide +kernel)) 11 := by decide +kernel

def row3148 : ProjectionRecord :=
  ⟨.defect,
    [⟨(17843097/10000000), (7703681/5000000), (37023857/10000000)⟩],
    .empty⟩

theorem checked3148 : row3148.check Seed.band07.val.rho (Seed.band07.val.signs[0]'(by decide +kernel)) 12 := by decide +kernel

def row3149 : ProjectionRecord :=
  ⟨.defect,
    [⟨(17681963/10000000), (1530001/1000000), (7336089/2000000)⟩],
    .empty⟩

theorem checked3149 : row3149.check Seed.band07.val.rho (Seed.band07.val.signs[0]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed224 : SignedCertificate Seed.band07.val.rho
    (Seed.band07.val.signs[0]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row3136, checked3136⟩
  | ⟨1, _⟩ => ⟨row3137, checked3137⟩
  | ⟨2, _⟩ => ⟨row3138, checked3138⟩
  | ⟨3, _⟩ => ⟨row3139, checked3139⟩
  | ⟨4, _⟩ => ⟨row3140, checked3140⟩
  | ⟨5, _⟩ => ⟨row3141, checked3141⟩
  | ⟨6, _⟩ => ⟨row3142, checked3142⟩
  | ⟨7, _⟩ => ⟨row3143, checked3143⟩
  | ⟨8, _⟩ => ⟨row3144, checked3144⟩
  | ⟨9, _⟩ => ⟨row3145, checked3145⟩
  | ⟨10, _⟩ => ⟨row3146, checked3146⟩
  | ⟨11, _⟩ => ⟨row3147, checked3147⟩
  | ⟨12, _⟩ => ⟨row3148, checked3148⟩
  | ⟨13, _⟩ => ⟨row3149, checked3149⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step16.Projection
