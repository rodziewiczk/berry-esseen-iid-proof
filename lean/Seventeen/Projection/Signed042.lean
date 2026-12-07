module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row588 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3673263/10000000), (839339/625000), (1828159/1250000)⟩],
    .empty⟩

theorem checked588 : row588.check Seed.band01.val.rho (Seed.band01.val.signs[10]'(by decide +kernel)) 0 := by decide +kernel

def row589 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1840767/5000000), (13352841/10000000), (146509/100000)⟩],
    .empty⟩

theorem checked589 : row589.check Seed.band01.val.rho (Seed.band01.val.signs[10]'(by decide +kernel)) 1 := by decide +kernel

def row590 : ProjectionRecord :=
  ⟨.defect,
    [⟨(922271/2500000), (6599923/5000000), (14672447/10000000)⟩],
    .empty⟩

theorem checked590 : row590.check Seed.band01.val.rho (Seed.band01.val.signs[10]'(by decide +kernel)) 2 := by decide +kernel

def row591 : ProjectionRecord :=
  ⟨.defect,
    [⟨(917871/2500000), (13009629/10000000), (1831823/1250000)⟩],
    .empty⟩

theorem checked591 : row591.check Seed.band01.val.rho (Seed.band01.val.signs[10]'(by decide +kernel)) 3 := by decide +kernel

def row592 : ProjectionRecord :=
  ⟨.defect,
    [⟨(45969/125000), (401761/312500), (733409/500000)⟩],
    .empty⟩

theorem checked592 : row592.check Seed.band01.val.rho (Seed.band01.val.signs[10]'(by decide +kernel)) 4 := by decide +kernel

def row593 : ProjectionRecord :=
  ⟨.defect,
    [⟨(736553/2000000), (12703/10000), (917361/625000)⟩],
    .empty⟩

theorem checked593 : row593.check Seed.band01.val.rho (Seed.band01.val.signs[10]'(by decide +kernel)) 5 := by decide +kernel

def row594 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1843599/5000000), (15687/12500), (7341703/5000000)⟩],
    .empty⟩

theorem checked594 : row594.check Seed.band01.val.rho (Seed.band01.val.signs[10]'(by decide +kernel)) 6 := by decide +kernel

def row595 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1845401/5000000), (12396181/10000000), (14685103/10000000)⟩],
    .empty⟩

theorem checked595 : row595.check Seed.band01.val.rho (Seed.band01.val.signs[10]'(by decide +kernel)) 7 := by decide +kernel

def row596 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3693561/10000000), (12242771/10000000), (14682901/10000000)⟩],
    .empty⟩

theorem checked596 : row596.check Seed.band01.val.rho (Seed.band01.val.signs[10]'(by decide +kernel)) 8 := by decide +kernel

def row597 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3695459/10000000), (12089399/10000000), (14676837/10000000)⟩],
    .empty⟩

theorem checked597 : row597.check Seed.band01.val.rho (Seed.band01.val.signs[10]'(by decide +kernel)) 9 := by decide +kernel

def row598 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3696483/10000000), (11936093/10000000), (14666947/10000000)⟩],
    .empty⟩

theorem checked598 : row598.check Seed.band01.val.rho (Seed.band01.val.signs[10]'(by decide +kernel)) 10 := by decide +kernel

def row599 : ProjectionRecord :=
  ⟨.defect,
    [⟨(735633/2000000), (2939177/2500000), (14627111/10000000)⟩],
    .empty⟩

theorem checked599 : row599.check Seed.band01.val.rho (Seed.band01.val.signs[10]'(by decide +kernel)) 11 := by decide +kernel

def row600 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(114919/312500), (11610297/10000000), (14609747/10000000)⟩],
    .empty⟩

theorem checked600 : row600.check Seed.band01.val.rho (Seed.band01.val.signs[10]'(by decide +kernel)) 12 := by decide +kernel

def row601 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(365299/1000000), (358249/312500), (3622101/2500000)⟩],
    .empty⟩

theorem checked601 : row601.check Seed.band01.val.rho (Seed.band01.val.signs[10]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed042 : SignedCertificate Seed.band01.val.rho
    (Seed.band01.val.signs[10]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row588, checked588⟩
  | ⟨1, _⟩ => ⟨row589, checked589⟩
  | ⟨2, _⟩ => ⟨row590, checked590⟩
  | ⟨3, _⟩ => ⟨row591, checked591⟩
  | ⟨4, _⟩ => ⟨row592, checked592⟩
  | ⟨5, _⟩ => ⟨row593, checked593⟩
  | ⟨6, _⟩ => ⟨row594, checked594⟩
  | ⟨7, _⟩ => ⟨row595, checked595⟩
  | ⟨8, _⟩ => ⟨row596, checked596⟩
  | ⟨9, _⟩ => ⟨row597, checked597⟩
  | ⟨10, _⟩ => ⟨row598, checked598⟩
  | ⟨11, _⟩ => ⟨row599, checked599⟩
  | ⟨12, _⟩ => ⟨row600, checked600⟩
  | ⟨13, _⟩ => ⟨row601, checked601⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Seventeen.Projection
