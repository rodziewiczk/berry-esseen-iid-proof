module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row154 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2447921/10000000), (60493/50000), (11698423/10000000)⟩],
    .empty⟩

theorem checked154 : row154.check Seed.band00.val.rho (Seed.band00.val.signs[11]'(by decide +kernel)) 0 := by decide +kernel

def row155 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2444821/10000000), (12079679/10000000), (1171843/1000000)⟩],
    .empty⟩

theorem checked155 : row155.check Seed.band00.val.rho (Seed.band00.val.signs[11]'(by decide +kernel)) 1 := by decide +kernel

def row156 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2430619/10000000), (5995051/5000000), (2934291/2500000)⟩],
    .empty⟩

theorem checked156 : row156.check Seed.band00.val.rho (Seed.band00.val.signs[11]'(by decide +kernel)) 2 := by decide +kernel

def row157 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2416443/10000000), (11900471/10000000), (94037/80000)⟩],
    .empty⟩

theorem checked157 : row157.check Seed.band00.val.rho (Seed.band00.val.signs[11]'(by decide +kernel)) 3 := by decide +kernel

def row158 : ProjectionRecord :=
  ⟨.defect,
    [⟨(240667/1000000), (11810789/10000000), (183919/156250)⟩],
    .empty⟩

theorem checked158 : row158.check Seed.band00.val.rho (Seed.band00.val.signs[11]'(by decide +kernel)) 4 := by decide +kernel

def row159 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1204319/5000000), (1465133/1250000), (5892869/5000000)⟩],
    .empty⟩

theorem checked159 : row159.check Seed.band00.val.rho (Seed.band00.val.signs[11]'(by decide +kernel)) 5 := by decide +kernel

def row160 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1205221/5000000), (116313/100000), (5899697/5000000)⟩],
    .empty⟩

theorem checked160 : row160.check Seed.band00.val.rho (Seed.band00.val.signs[11]'(by decide +kernel)) 6 := by decide +kernel

def row161 : ProjectionRecord :=
  ⟨.defect,
    [⟨(603019/2500000), (90168/78125), (5905893/5000000)⟩],
    .empty⟩

theorem checked161 : row161.check Seed.band00.val.rho (Seed.band00.val.signs[11]'(by decide +kernel)) 7 := by decide +kernel

def row162 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2413537/10000000), (11451681/10000000), (11822917/10000000)⟩,
     ⟨(820103/5000000), (3051367/5000000), (7069441/10000000)⟩],
    .empty⟩

theorem checked162 : row162.check Seed.band00.val.rho (Seed.band00.val.signs[11]'(by decide +kernel)) 8 := by decide +kernel

def row163 : ProjectionRecord :=
  ⟨.defect,
    [⟨(120741/500000), (11361837/10000000), (11832791/10000000)⟩,
     ⟨(1637347/10000000), (6051531/10000000), (7068483/10000000)⟩],
    .empty⟩

theorem checked163 : row163.check Seed.band00.val.rho (Seed.band00.val.signs[11]'(by decide +kernel)) 9 := by decide +kernel

def row164 : ProjectionRecord :=
  ⟨.defect,
    [⟨(600039/2500000), (11242551/10000000), (11812577/10000000)⟩,
     ⟨(817001/5000000), (5998819/10000000), (3531541/5000000)⟩],
    .empty⟩

theorem checked164 : row164.check Seed.band00.val.rho (Seed.band00.val.signs[11]'(by decide +kernel)) 10 := by decide +kernel

def row165 : ProjectionRecord :=
  ⟨.defect,
    [⟨(150067/625000), (11152629/10000000), (5909997/5000000)⟩,
     ⟨(40771/250000), (5947531/10000000), (3529841/5000000)⟩],
    .empty⟩

theorem checked165 : row165.check Seed.band00.val.rho (Seed.band00.val.signs[11]'(by decide +kernel)) 11 := by decide +kernel

def row166 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2401799/10000000), (11062703/10000000), (11826163/10000000)⟩,
     ⟨(406899/2500000), (2948101/5000000), (7055681/10000000)⟩],
    .empty⟩

theorem checked166 : row166.check Seed.band00.val.rho (Seed.band00.val.signs[11]'(by decide +kernel)) 12 := by decide +kernel

def row167 : ProjectionRecord :=
  ⟨.defect,
    [⟨(597801/2500000), (5486389/5000000), (11763131/10000000)⟩,
     ⟨(809663/5000000), (5843507/10000000), (7009781/10000000)⟩],
    .empty⟩

theorem checked167 : row167.check Seed.band00.val.rho (Seed.band00.val.signs[11]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed011 : SignedCertificate Seed.band00.val.rho
    (Seed.band00.val.signs[11]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row154, checked154⟩
  | ⟨1, _⟩ => ⟨row155, checked155⟩
  | ⟨2, _⟩ => ⟨row156, checked156⟩
  | ⟨3, _⟩ => ⟨row157, checked157⟩
  | ⟨4, _⟩ => ⟨row158, checked158⟩
  | ⟨5, _⟩ => ⟨row159, checked159⟩
  | ⟨6, _⟩ => ⟨row160, checked160⟩
  | ⟨7, _⟩ => ⟨row161, checked161⟩
  | ⟨8, _⟩ => ⟨row162, checked162⟩
  | ⟨9, _⟩ => ⟨row163, checked163⟩
  | ⟨10, _⟩ => ⟨row164, checked164⟩
  | ⟨11, _⟩ => ⟨row165, checked165⟩
  | ⟨12, _⟩ => ⟨row166, checked166⟩
  | ⟨13, _⟩ => ⟨row167, checked167⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Eighteen.Projection
