module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row658 : ProjectionRecord :=
  ⟨.defect,
    [⟨(628631/2500000), (3195091/2500000), (10860173/10000000)⟩],
    .empty⟩

theorem checked658 : row658.check Seed.band01.val.rho (Seed.band01.val.signs[15]'(by decide +kernel)) 0 := by decide +kernel

def row659 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2515691/10000000), (12776839/10000000), (10917307/10000000)⟩],
    .empty⟩

theorem checked659 : row659.check Seed.band01.val.rho (Seed.band01.val.signs[15]'(by decide +kernel)) 1 := by decide +kernel

def row660 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2485421/10000000), (6304331/5000000), (5485369/5000000)⟩],
    .empty⟩

theorem checked660 : row660.check Seed.band01.val.rho (Seed.band01.val.signs[15]'(by decide +kernel)) 2 := by decide +kernel

def row661 : ProjectionRecord :=
  ⟨.defect,
    [⟨(306889/1250000), (6219981/5000000), (11022003/10000000)⟩],
    .empty⟩

theorem checked661 : row661.check Seed.band01.val.rho (Seed.band01.val.signs[15]'(by decide +kernel)) 3 := by decide +kernel

def row662 : ProjectionRecord :=
  ⟨.defect,
    [⟨(151549/625000), (6135387/5000000), (1383613/1250000)⟩],
    .empty⟩

theorem checked662 : row662.check Seed.band01.val.rho (Seed.band01.val.signs[15]'(by decide +kernel)) 4 := by decide +kernel

def row663 : ProjectionRecord :=
  ⟨.defect,
    [⟨(299307/1250000), (12101133/10000000), (11111439/10000000)⟩],
    .empty⟩

theorem checked663 : row663.check Seed.band01.val.rho (Seed.band01.val.signs[15]'(by decide +kernel)) 5 := by decide +kernel

def row664 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2364151/10000000), (477243/400000), (11149611/10000000)⟩],
    .empty⟩

theorem checked664 : row664.check Seed.band01.val.rho (Seed.band01.val.signs[15]'(by decide +kernel)) 6 := by decide +kernel

def row665 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2333889/10000000), (2940159/2500000), (5591713/5000000)⟩],
    .empty⟩

theorem checked665 : row665.check Seed.band01.val.rho (Seed.band01.val.signs[15]'(by decide +kernel)) 7 := by decide +kernel

def row666 : ProjectionRecord :=
  ⟨.defect,
    [⟨(92457/400000), (58033/50000), (5612931/5000000)⟩],
    .empty⟩

theorem checked666 : row666.check Seed.band01.val.rho (Seed.band01.val.signs[15]'(by decide +kernel)) 8 := by decide +kernel

def row667 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2302169/10000000), (11514799/10000000), (708057/625000)⟩],
    .empty⟩

theorem checked667 : row667.check Seed.band01.val.rho (Seed.band01.val.signs[15]'(by decide +kernel)) 9 := by decide +kernel

def row668 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2301099/10000000), (357073/312500), (11433469/10000000)⟩],
    .empty⟩

theorem checked668 : row668.check Seed.band01.val.rho (Seed.band01.val.signs[15]'(by decide +kernel)) 10 := by decide +kernel

def row669 : ProjectionRecord :=
  ⟨.defect,
    [⟨(290563/1250000), (566799/500000), (11533997/10000000)⟩,
     ⟨(703281/5000000), (2782201/5000000), (6493237/10000000)⟩],
    .empty⟩

theorem checked669 : row669.check Seed.band01.val.rho (Seed.band01.val.signs[15]'(by decide +kernel)) 11 := by decide +kernel

def row670 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(1173669/5000000), (5621889/5000000), (2907581/2500000)⟩],
    .empty⟩

theorem checked670 : row670.check Seed.band01.val.rho (Seed.band01.val.signs[15]'(by decide +kernel)) 12 := by decide +kernel

def row671 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(468523/2000000), (445991/400000), (11569501/10000000)⟩],
    .empty⟩

theorem checked671 : row671.check Seed.band01.val.rho (Seed.band01.val.signs[15]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed047 : SignedCertificate Seed.band01.val.rho
    (Seed.band01.val.signs[15]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row658, checked658⟩
  | ⟨1, _⟩ => ⟨row659, checked659⟩
  | ⟨2, _⟩ => ⟨row660, checked660⟩
  | ⟨3, _⟩ => ⟨row661, checked661⟩
  | ⟨4, _⟩ => ⟨row662, checked662⟩
  | ⟨5, _⟩ => ⟨row663, checked663⟩
  | ⟨6, _⟩ => ⟨row664, checked664⟩
  | ⟨7, _⟩ => ⟨row665, checked665⟩
  | ⟨8, _⟩ => ⟨row666, checked666⟩
  | ⟨9, _⟩ => ⟨row667, checked667⟩
  | ⟨10, _⟩ => ⟨row668, checked668⟩
  | ⟨11, _⟩ => ⟨row669, checked669⟩
  | ⟨12, _⟩ => ⟨row670, checked670⟩
  | ⟨13, _⟩ => ⟨row671, checked671⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Eighteen.Projection
