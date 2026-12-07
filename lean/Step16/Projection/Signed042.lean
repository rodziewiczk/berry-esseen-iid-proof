module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row588 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3985297/10000000), (3386939/2500000), (3685477/2500000)⟩],
    .empty⟩

theorem checked588 : row588.check Seed.band01.val.rho (Seed.band01.val.signs[10]'(by decide +kernel)) 0 := by decide +kernel

def row589 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1997449/5000000), (13468923/10000000), (14770631/10000000)⟩],
    .empty⟩

theorem checked589 : row589.check Seed.band01.val.rho (Seed.band01.val.signs[10]'(by decide +kernel)) 1 := by decide +kernel

def row590 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4003783/10000000), (3328997/2500000), (7397709/5000000)⟩],
    .empty⟩

theorem checked590 : row590.check Seed.band01.val.rho (Seed.band01.val.signs[10]'(by decide +kernel)) 2 := by decide +kernel

def row591 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1002981/2500000), (1316293/1000000), (1852037/1250000)⟩],
    .empty⟩

theorem checked591 : row591.check Seed.band01.val.rho (Seed.band01.val.signs[10]'(by decide +kernel)) 3 := by decide +kernel

def row592 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1995619/5000000), (6485019/5000000), (14795589/10000000)⟩],
    .empty⟩

theorem checked592 : row592.check Seed.band01.val.rho (Seed.band01.val.signs[10]'(by decide +kernel)) 4 := by decide +kernel

def row593 : ProjectionRecord :=
  ⟨.defect,
    [⟨(799563/2000000), (320419/250000), (7404433/5000000)⟩],
    .empty⟩

theorem checked593 : row593.check Seed.band01.val.rho (Seed.band01.val.signs[10]'(by decide +kernel)) 5 := by decide +kernel

def row594 : ProjectionRecord :=
  ⟨.defect,
    [⟨(160143/400000), (158293/125000), (2963663/2000000)⟩],
    .empty⟩

theorem checked594 : row594.check Seed.band01.val.rho (Seed.band01.val.signs[10]'(by decide +kernel)) 6 := by decide +kernel

def row595 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4008499/10000000), (1563763/1250000), (2964793/2000000)⟩],
    .empty⟩

theorem checked595 : row595.check Seed.band01.val.rho (Seed.band01.val.signs[10]'(by decide +kernel)) 7 := by decide +kernel

def row596 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4012567/10000000), (12356781/10000000), (1853231/1250000)⟩],
    .empty⟩

theorem checked596 : row596.check Seed.band01.val.rho (Seed.band01.val.signs[10]'(by decide +kernel)) 8 := by decide +kernel

def row597 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4015763/10000000), (12203499/10000000), (14823999/10000000)⟩,
     ⟨(1357001/5000000), (6930487/10000000), (1098201/1250000)⟩],
    .empty⟩

theorem checked597 : row597.check Seed.band01.val.rho (Seed.band01.val.signs[10]'(by decide +kernel)) 9 := by decide +kernel

def row598 : ProjectionRecord :=
  ⟨.defect,
    [⟨(401807/1000000), (12050287/10000000), (14818451/10000000)⟩,
     ⟨(2707687/10000000), (6841543/10000000), (4386327/5000000)⟩],
    .empty⟩

theorem checked598 : row598.check Seed.band01.val.rho (Seed.band01.val.signs[10]'(by decide +kernel)) 10 := by decide +kernel

def row599 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1004869/2500000), (11897173/10000000), (7404619/5000000)⟩,
     ⟨(1350567/5000000), (6752447/10000000), (8758701/10000000)⟩],
    .empty⟩

theorem checked599 : row599.check Seed.band01.val.rho (Seed.band01.val.signs[10]'(by decide +kernel)) 11 := by decide +kernel

def row600 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1999501/5000000), (11718093/10000000), (1476883/1000000)⟩,
     ⟨(2693559/10000000), (6661303/10000000), (4369457/5000000)⟩],
    .empty⟩

theorem checked600 : row600.check Seed.band01.val.rho (Seed.band01.val.signs[10]'(by decide +kernel)) 12 := by decide +kernel

def row601 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1987117/5000000), (5785921/5000000), (14652731/10000000)⟩,
     ⟨(1337369/5000000), (1313823/2000000), (4328751/5000000)⟩],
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

end Sharp.Step16.Projection
