module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row504 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1065123/2000000), (3375723/2500000), (3788197/2000000)⟩],
    .empty⟩

theorem checked504 : row504.check Seed.band01.val.rho (Seed.band01.val.signs[4]'(by decide +kernel)) 0 := by decide +kernel

def row505 : ProjectionRecord :=
  ⟨.defect,
    [⟨(333047/625000), (842719/625000), (4732093/2500000)⟩],
    .empty⟩

theorem checked505 : row505.check Seed.band01.val.rho (Seed.band01.val.signs[4]'(by decide +kernel)) 1 := by decide +kernel

def row506 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5331403/10000000), (2679699/2000000), (18913963/10000000)⟩],
    .empty⟩

theorem checked506 : row506.check Seed.band01.val.rho (Seed.band01.val.signs[4]'(by decide +kernel)) 2 := by decide +kernel

def row507 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5333567/10000000), (13299079/10000000), (18897773/10000000)⟩],
    .empty⟩

theorem checked507 : row507.check Seed.band01.val.rho (Seed.band01.val.signs[4]'(by decide +kernel)) 3 := by decide +kernel

def row508 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5316783/10000000), (13173767/10000000), (3771361/2000000)⟩],
    .empty⟩

theorem checked508 : row508.check Seed.band01.val.rho (Seed.band01.val.signs[4]'(by decide +kernel)) 4 := by decide +kernel

def row509 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5317963/10000000), (13074591/10000000), (18837143/10000000)⟩],
    .empty⟩

theorem checked509 : row509.check Seed.band01.val.rho (Seed.band01.val.signs[4]'(by decide +kernel)) 5 := by decide +kernel

def row510 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5318649/10000000), (12975541/10000000), (18815743/10000000)⟩],
    .empty⟩

theorem checked510 : row510.check Seed.band01.val.rho (Seed.band01.val.signs[4]'(by decide +kernel)) 6 := by decide +kernel

def row511 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2659419/5000000), (12876623/10000000), (18792621/10000000)⟩],
    .empty⟩

theorem checked511 : row511.check Seed.band01.val.rho (Seed.band01.val.signs[4]'(by decide +kernel)) 7 := by decide +kernel

def row512 : ProjectionRecord :=
  ⟨.defect,
    [⟨(531853/1000000), (2555569/2000000), (1172987/625000)⟩],
    .empty⟩

theorem checked512 : row512.check Seed.band01.val.rho (Seed.band01.val.signs[4]'(by decide +kernel)) 8 := by decide +kernel

def row513 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1329431/2500000), (634017/500000), (18741271/10000000)⟩],
    .empty⟩

theorem checked513 : row513.check Seed.band01.val.rho (Seed.band01.val.signs[4]'(by decide +kernel)) 9 := by decide +kernel

def row514 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2646589/5000000), (784673/625000), (4671089/2500000)⟩],
    .empty⟩

theorem checked514 : row514.check Seed.band01.val.rho (Seed.band01.val.signs[4]'(by decide +kernel)) 10 := by decide +kernel

def row515 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5291373/10000000), (12460671/10000000), (3730909/2000000)⟩],
    .empty⟩

theorem checked515 : row515.check Seed.band01.val.rho (Seed.band01.val.signs[4]'(by decide +kernel)) 11 := by decide +kernel

def row516 : ProjectionRecord :=
  ⟨.defect,
    [⟨(105571/200000), (6183349/5000000), (1858343/1000000)⟩],
    .empty⟩

theorem checked516 : row516.check Seed.band01.val.rho (Seed.band01.val.signs[4]'(by decide +kernel)) 12 := by decide +kernel

def row517 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1311653/2500000), (1534107/1250000), (1844023/1000000)⟩],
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

end Sharp.Seventeen.Projection
