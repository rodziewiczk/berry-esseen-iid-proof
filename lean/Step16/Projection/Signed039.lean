module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row546 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4859539/10000000), (13675801/10000000), (211427/125000)⟩],
    .empty⟩

theorem checked546 : row546.check Seed.band01.val.rho (Seed.band01.val.signs[7]'(by decide +kernel)) 0 := by decide +kernel

def row547 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4866373/10000000), (6810861/5000000), (3383679/2000000)⟩],
    .empty⟩

theorem checked547 : row547.check Seed.band01.val.rho (Seed.band01.val.signs[7]'(by decide +kernel)) 1 := by decide +kernel

def row548 : ProjectionRecord :=
  ⟨.defect,
    [⟨(302777/625000), (6725257/5000000), (16884583/10000000)⟩],
    .empty⟩

theorem checked548 : row548.check Seed.band01.val.rho (Seed.band01.val.signs[7]'(by decide +kernel)) 2 := by decide +kernel

def row549 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4849817/10000000), (13317513/10000000), (16882929/10000000)⟩],
    .empty⟩

theorem checked549 : row549.check Seed.band01.val.rho (Seed.band01.val.signs[7]'(by decide +kernel)) 3 := by decide +kernel

def row550 : ProjectionRecord :=
  ⟨.defect,
    [⟨(242723/500000), (659231/500000), (3375663/2000000)⟩],
    .empty⟩

theorem checked550 : row550.check Seed.band01.val.rho (Seed.band01.val.signs[7]'(by decide +kernel)) 4 := by decide +kernel

def row551 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4858353/10000000), (13051851/10000000), (16870767/10000000)⟩],
    .empty⟩

theorem checked551 : row551.check Seed.band01.val.rho (Seed.band01.val.signs[7]'(by decide +kernel)) 5 := by decide +kernel

def row552 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1215371/2500000), (12919223/10000000), (16860313/10000000)⟩],
    .empty⟩

theorem checked552 : row552.check Seed.band01.val.rho (Seed.band01.val.signs[7]'(by decide +kernel)) 6 := by decide +kernel

def row553 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4863847/10000000), (51147/40000), (16846981/10000000)⟩],
    .empty⟩

theorem checked553 : row553.check Seed.band01.val.rho (Seed.band01.val.signs[7]'(by decide +kernel)) 7 := by decide +kernel

def row554 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4865433/10000000), (253089/200000), (16830799/10000000)⟩],
    .empty⟩

theorem checked554 : row554.check Seed.band01.val.rho (Seed.band01.val.signs[7]'(by decide +kernel)) 8 := by decide +kernel

def row555 : ProjectionRecord :=
  ⟨.defect,
    [⟨(484527/1000000), (3123421/2500000), (16786037/10000000)⟩],
    .empty⟩

theorem checked555 : row555.check Seed.band01.val.rho (Seed.band01.val.signs[7]'(by decide +kernel)) 9 := by decide +kernel

def row556 : ProjectionRecord :=
  ⟨.defect,
    [⟨(969057/2000000), (6180883/5000000), (167643/100000)⟩,
     ⟨(3416541/10000000), (7470507/10000000), (10065691/10000000)⟩],
    .empty⟩

theorem checked556 : row556.check Seed.band01.val.rho (Seed.band01.val.signs[7]'(by decide +kernel)) 10 := by decide +kernel

def row557 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4844507/10000000), (3057943/2500000), (4184949/2500000)⟩,
     ⟨(3410369/10000000), (7393353/10000000), (5023537/5000000)⟩],
    .empty⟩

theorem checked557 : row557.check Seed.band01.val.rho (Seed.band01.val.signs[7]'(by decide +kernel)) 11 := by decide +kernel

def row558 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4842931/10000000), (2421193/2000000), (8356277/5000000)⟩,
     ⟨(850957/2500000), (3658071/5000000), (10026897/10000000)⟩],
    .empty⟩

theorem checked558 : row558.check Seed.band01.val.rho (Seed.band01.val.signs[7]'(by decide +kernel)) 12 := by decide +kernel

def row559 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2404293/5000000), (2396069/2000000), (517553/312500)⟩,
     ⟨(105669/312500), (3617421/5000000), (9926843/10000000)⟩],
    .empty⟩

theorem checked559 : row559.check Seed.band01.val.rho (Seed.band01.val.signs[7]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed039 : SignedCertificate Seed.band01.val.rho
    (Seed.band01.val.signs[7]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row546, checked546⟩
  | ⟨1, _⟩ => ⟨row547, checked547⟩
  | ⟨2, _⟩ => ⟨row548, checked548⟩
  | ⟨3, _⟩ => ⟨row549, checked549⟩
  | ⟨4, _⟩ => ⟨row550, checked550⟩
  | ⟨5, _⟩ => ⟨row551, checked551⟩
  | ⟨6, _⟩ => ⟨row552, checked552⟩
  | ⟨7, _⟩ => ⟨row553, checked553⟩
  | ⟨8, _⟩ => ⟨row554, checked554⟩
  | ⟨9, _⟩ => ⟨row555, checked555⟩
  | ⟨10, _⟩ => ⟨row556, checked556⟩
  | ⟨11, _⟩ => ⟨row557, checked557⟩
  | ⟨12, _⟩ => ⟨row558, checked558⟩
  | ⟨13, _⟩ => ⟨row559, checked559⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step16.Projection
