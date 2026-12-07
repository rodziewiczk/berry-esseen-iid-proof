module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row3136 : ProjectionRecord :=
  ⟨.defect,
    [⟨(655077/400000), (508937/312500), (19618119/5000000)⟩],
    .empty⟩

theorem checked3136 : row3136.check Seed.band07.val.rho (Seed.band07.val.signs[0]'(by decide +kernel)) 0 := by decide +kernel

def row3137 : ProjectionRecord :=
  ⟨.defect,
    [⟨(16324631/10000000), (16240887/10000000), (39066251/10000000)⟩],
    .empty⟩

theorem checked3137 : row3137.check Seed.band07.val.rho (Seed.band07.val.signs[0]'(by decide +kernel)) 1 := by decide +kernel

def row3138 : ProjectionRecord :=
  ⟨.defect,
    [⟨(16292559/10000000), (16213467/10000000), (19455563/5000000)⟩],
    .empty⟩

theorem checked3138 : row3138.check Seed.band07.val.rho (Seed.band07.val.signs[0]'(by decide +kernel)) 2 := by decide +kernel

def row3139 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2029747/1250000), (1610871/1000000), (9684697/2500000)⟩],
    .empty⟩

theorem checked3139 : row3139.check Seed.band07.val.rho (Seed.band07.val.signs[0]'(by decide +kernel)) 3 := by decide +kernel

def row3140 : ProjectionRecord :=
  ⟨.defect,
    [⟨(810199/500000), (16021501/10000000), (1929079/500000)⟩],
    .empty⟩

theorem checked3140 : row3140.check Seed.band07.val.rho (Seed.band07.val.signs[0]'(by decide +kernel)) 4 := by decide +kernel

def row3141 : ProjectionRecord :=
  ⟨.defect,
    [⟨(16132917/10000000), (7950691/5000000), (19198143/5000000)⟩],
    .empty⟩

theorem checked3141 : row3141.check Seed.band07.val.rho (Seed.band07.val.signs[0]'(by decide +kernel)) 5 := by decide +kernel

def row3142 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4024261/2500000), (15814343/10000000), (3823707/1000000)⟩],
    .empty⟩

theorem checked3142 : row3142.check Seed.band07.val.rho (Seed.band07.val.signs[0]'(by decide +kernel)) 6 := by decide +kernel

def row3143 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3207923/2000000), (3141719/2000000), (19030707/5000000)⟩],
    .empty⟩

theorem checked3143 : row3143.check Seed.band07.val.rho (Seed.band07.val.signs[0]'(by decide +kernel)) 7 := by decide +kernel

def row3144 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8000957/5000000), (15621717/10000000), (7580049/2000000)⟩],
    .empty⟩

theorem checked3144 : row3144.check Seed.band07.val.rho (Seed.band07.val.signs[0]'(by decide +kernel)) 8 := by decide +kernel

def row3145 : ProjectionRecord :=
  ⟨.defect,
    [⟨(15928279/10000000), (3875787/2500000), (37711903/10000000)⟩],
    .empty⟩

theorem checked3145 : row3145.check Seed.band07.val.rho (Seed.band07.val.signs[0]'(by decide +kernel)) 9 := by decide +kernel

def row3146 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7938479/5000000), (3854121/2500000), (37524927/10000000)⟩],
    .empty⟩

theorem checked3146 : row3146.check Seed.band07.val.rho (Seed.band07.val.signs[0]'(by decide +kernel)) 10 := by decide +kernel

def row3147 : ProjectionRecord :=
  ⟨.defect,
    [⟨(15738581/10000000), (15311591/10000000), (37188167/10000000)⟩],
    .empty⟩

theorem checked3147 : row3147.check Seed.band07.val.rho (Seed.band07.val.signs[0]'(by decide +kernel)) 11 := by decide +kernel

def row3148 : ProjectionRecord :=
  ⟨.defect,
    [⟨(15619373/10000000), (15225131/10000000), (9216069/2500000)⟩],
    .empty⟩

theorem checked3148 : row3148.check Seed.band07.val.rho (Seed.band07.val.signs[0]'(by decide +kernel)) 12 := by decide +kernel

def row3149 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3095779/2000000), (7560343/5000000), (36522673/10000000)⟩],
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

end Sharp.Eighteen.Projection
