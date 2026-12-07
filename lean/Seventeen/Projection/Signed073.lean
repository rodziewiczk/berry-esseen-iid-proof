module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1022 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4925753/10000000), (14557341/10000000), (17542381/10000000)⟩],
    .empty⟩

theorem checked1022 : row1022.check Seed.band02.val.rho (Seed.band02.val.signs[9]'(by decide +kernel)) 0 := by decide +kernel

def row1023 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2469907/5000000), (14425607/10000000), (8777729/5000000)⟩],
    .empty⟩

theorem checked1023 : row1023.check Seed.band02.val.rho (Seed.band02.val.signs[9]'(by decide +kernel)) 1 := by decide +kernel

def row1024 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4952073/10000000), (14216893/10000000), (8780501/5000000)⟩],
    .empty⟩

theorem checked1024 : row1024.check Seed.band02.val.rho (Seed.band02.val.signs[9]'(by decide +kernel)) 2 := by decide +kernel

def row1025 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1235701/2500000), (13981323/10000000), (8767279/5000000)⟩],
    .empty⟩

theorem checked1025 : row1025.check Seed.band02.val.rho (Seed.band02.val.signs[9]'(by decide +kernel)) 3 := by decide +kernel

def row1026 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2475663/5000000), (3443171/2500000), (1752547/1000000)⟩],
    .empty⟩

theorem checked1026 : row1026.check Seed.band02.val.rho (Seed.band02.val.signs[9]'(by decide +kernel)) 4 := by decide +kernel

def row1027 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2478961/5000000), (13564179/10000000), (3501833/2000000)⟩],
    .empty⟩

theorem checked1027 : row1027.check Seed.band02.val.rho (Seed.band02.val.signs[9]'(by decide +kernel)) 5 := by decide +kernel

def row1028 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4962563/10000000), (13355867/10000000), (3497151/2000000)⟩],
    .empty⟩

theorem checked1028 : row1028.check Seed.band02.val.rho (Seed.band02.val.signs[9]'(by decide +kernel)) 6 := by decide +kernel

def row1029 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4938033/10000000), (524419/400000), (108887/62500)⟩],
    .empty⟩

theorem checked1029 : row1029.check Seed.band02.val.rho (Seed.band02.val.signs[9]'(by decide +kernel)) 7 := by decide +kernel

def row1030 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2469347/5000000), (2580541/2000000), (17384763/10000000)⟩],
    .empty⟩

theorem checked1030 : row1030.check Seed.band02.val.rho (Seed.band02.val.signs[9]'(by decide +kernel)) 8 := by decide +kernel

def row1031 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4937339/10000000), (3173827/2500000), (8670417/5000000)⟩],
    .empty⟩

theorem checked1031 : row1031.check Seed.band02.val.rho (Seed.band02.val.signs[9]'(by decide +kernel)) 9 := by decide +kernel

def row1032 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4933959/10000000), (2499049/2000000), (17290249/10000000)⟩],
    .empty⟩

theorem checked1032 : row1032.check Seed.band02.val.rho (Seed.band02.val.signs[9]'(by decide +kernel)) 10 := by decide +kernel

def row1033 : ProjectionRecord :=
  ⟨.defect,
    [⟨(306827/625000), (12271821/10000000), (17209629/10000000)⟩],
    .empty⟩

theorem checked1033 : row1033.check Seed.band02.val.rho (Seed.band02.val.signs[9]'(by decide +kernel)) 11 := by decide +kernel

def row1034 : ProjectionRecord :=
  ⟨.defect,
    [⟨(490179/1000000), (377323/312500), (17146143/10000000)⟩],
    .empty⟩

theorem checked1034 : row1034.check Seed.band02.val.rho (Seed.band02.val.signs[9]'(by decide +kernel)) 12 := by decide +kernel

def row1035 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2412873/5000000), (2368603/2000000), (3379411/2000000)⟩],
    .empty⟩

theorem checked1035 : row1035.check Seed.band02.val.rho (Seed.band02.val.signs[9]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed073 : SignedCertificate Seed.band02.val.rho
    (Seed.band02.val.signs[9]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row1022, checked1022⟩
  | ⟨1, _⟩ => ⟨row1023, checked1023⟩
  | ⟨2, _⟩ => ⟨row1024, checked1024⟩
  | ⟨3, _⟩ => ⟨row1025, checked1025⟩
  | ⟨4, _⟩ => ⟨row1026, checked1026⟩
  | ⟨5, _⟩ => ⟨row1027, checked1027⟩
  | ⟨6, _⟩ => ⟨row1028, checked1028⟩
  | ⟨7, _⟩ => ⟨row1029, checked1029⟩
  | ⟨8, _⟩ => ⟨row1030, checked1030⟩
  | ⟨9, _⟩ => ⟨row1031, checked1031⟩
  | ⟨10, _⟩ => ⟨row1032, checked1032⟩
  | ⟨11, _⟩ => ⟨row1033, checked1033⟩
  | ⟨12, _⟩ => ⟨row1034, checked1034⟩
  | ⟨13, _⟩ => ⟨row1035, checked1035⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Seventeen.Projection
