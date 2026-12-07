module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row504 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4968411/10000000), (3353917/2500000), (18861241/10000000)⟩],
    .empty⟩

theorem checked504 : row504.check Seed.band01.val.rho (Seed.band01.val.signs[4]'(by decide +kernel)) 0 := by decide +kernel

def row505 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1242841/2500000), (3349113/2500000), (4712209/2500000)⟩],
    .empty⟩

theorem checked505 : row505.check Seed.band01.val.rho (Seed.band01.val.signs[4]'(by decide +kernel)) 1 := by decide +kernel

def row506 : ProjectionRecord :=
  ⟨.defect,
    [⟨(248693/500000), (3327891/2500000), (18834631/10000000)⟩],
    .empty⟩

theorem checked506 : row506.check Seed.band01.val.rho (Seed.band01.val.signs[4]'(by decide +kernel)) 2 := by decide +kernel

def row507 : ProjectionRecord :=
  ⟨.defect,
    [⟨(621987/1250000), (6606129/5000000), (18818641/10000000)⟩],
    .empty⟩

theorem checked507 : row507.check Seed.band01.val.rho (Seed.band01.val.signs[4]'(by decide +kernel)) 3 := by decide +kernel

def row508 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2480519/5000000), (1308837/1000000), (18779063/10000000)⟩],
    .empty⟩

theorem checked508 : row508.check Seed.band01.val.rho (Seed.band01.val.signs[4]'(by decide +kernel)) 4 := by decide +kernel

def row509 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4962147/10000000), (2597861/2000000), (2344949/1250000)⟩],
    .empty⟩

theorem checked509 : row509.check Seed.band01.val.rho (Seed.band01.val.signs[4]'(by decide +kernel)) 5 := by decide +kernel

def row510 : ProjectionRecord :=
  ⟨.defect,
    [⟨(496279/1000000), (12890367/10000000), (18738381/10000000)⟩],
    .empty⟩

theorem checked510 : row510.check Seed.band01.val.rho (Seed.band01.val.signs[4]'(by decide +kernel)) 6 := by decide +kernel

def row511 : ProjectionRecord :=
  ⟨.defect,
    [⟨(992593/2000000), (3197891/2500000), (4678861/2500000)⟩],
    .empty⟩

theorem checked511 : row511.check Seed.band01.val.rho (Seed.band01.val.signs[4]'(by decide +kernel)) 7 := by decide +kernel

def row512 : ProjectionRecord :=
  ⟨.defect,
    [⟨(496267/1000000), (6346719/5000000), (18690797/10000000)⟩],
    .empty⟩

theorem checked512 : row512.check Seed.band01.val.rho (Seed.band01.val.signs[4]'(by decide +kernel)) 8 := by decide +kernel

def row513 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2480953/5000000), (3149803/2500000), (2333057/1250000)⟩],
    .empty⟩

theorem checked513 : row513.check Seed.band01.val.rho (Seed.band01.val.signs[4]'(by decide +kernel)) 9 := by decide +kernel

def row514 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4940267/10000000), (155947/125000), (3721917/2000000)⟩],
    .empty⟩

theorem checked514 : row514.check Seed.band01.val.rho (Seed.band01.val.signs[4]'(by decide +kernel)) 10 := by decide +kernel

def row515 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4938561/10000000), (12381777/10000000), (2322493/1250000)⟩],
    .empty⟩

theorem checked515 : row515.check Seed.band01.val.rho (Seed.band01.val.signs[4]'(by decide +kernel)) 11 := by decide +kernel

def row516 : ProjectionRecord :=
  ⟨.defect,
    [⟨(492647/1000000), (12287921/10000000), (18508931/10000000)⟩],
    .empty⟩

theorem checked516 : row516.check Seed.band01.val.rho (Seed.band01.val.signs[4]'(by decide +kernel)) 12 := by decide +kernel

def row517 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4896361/10000000), (12194197/10000000), (18365717/10000000)⟩],
    .empty⟩

theorem checked517 : row517.check Seed.band01.val.rho (Seed.band01.val.signs[4]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed036 : SignedCertificate Seed.band01.val.rho
    (Seed.band01.val.signs[4]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row504, checked504⟩
  | ⟨1, _⟩ => ⟨row505, checked505⟩
  | ⟨2, _⟩ => ⟨row506, checked506⟩
  | ⟨3, _⟩ => ⟨row507, checked507⟩
  | ⟨4, _⟩ => ⟨row508, checked508⟩
  | ⟨5, _⟩ => ⟨row509, checked509⟩
  | ⟨6, _⟩ => ⟨row510, checked510⟩
  | ⟨7, _⟩ => ⟨row511, checked511⟩
  | ⟨8, _⟩ => ⟨row512, checked512⟩
  | ⟨9, _⟩ => ⟨row513, checked513⟩
  | ⟨10, _⟩ => ⟨row514, checked514⟩
  | ⟨11, _⟩ => ⟨row515, checked515⟩
  | ⟨12, _⟩ => ⟨row516, checked516⟩
  | ⟨13, _⟩ => ⟨row517, checked517⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Eighteen.Projection
