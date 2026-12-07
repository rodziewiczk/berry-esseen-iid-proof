module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1022 : ProjectionRecord :=
  ⟨.defect,
    [⟨(290497/500000), (7412619/5000000), (8898477/5000000)⟩],
    .empty⟩

theorem checked1022 : row1022.check Seed.band02.val.rho (Seed.band02.val.signs[9]'(by decide +kernel)) 0 := by decide +kernel

def row1023 : ProjectionRecord :=
  ⟨.defect,
    [⟨(728433/1250000), (14690027/10000000), (1113363/625000)⟩],
    .empty⟩

theorem checked1023 : row1023.check Seed.band02.val.rho (Seed.band02.val.signs[9]'(by decide +kernel)) 1 := by decide +kernel

def row1024 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2921523/5000000), (90507/62500), (4455851/2500000)⟩],
    .empty⟩

theorem checked1024 : row1024.check Seed.band02.val.rho (Seed.band02.val.signs[9]'(by decide +kernel)) 2 := by decide +kernel

def row1025 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2915447/5000000), (14241933/10000000), (8899033/5000000)⟩],
    .empty⟩

theorem checked1025 : row1025.check Seed.band02.val.rho (Seed.band02.val.signs[9]'(by decide +kernel)) 3 := by decide +kernel

def row1026 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5842431/10000000), (3508279/2500000), (889679/500000)⟩],
    .empty⟩

theorem checked1026 : row1026.check Seed.band02.val.rho (Seed.band02.val.signs[9]'(by decide +kernel)) 4 := by decide +kernel

def row1027 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1462969/2500000), (2764887/2000000), (4445533/2500000)⟩],
    .empty⟩

theorem checked1027 : row1027.check Seed.band02.val.rho (Seed.band02.val.signs[9]'(by decide +kernel)) 5 := by decide +kernel

def row1028 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5859191/10000000), (13615949/10000000), (4440957/2500000)⟩],
    .empty⟩

theorem checked1028 : row1028.check Seed.band02.val.rho (Seed.band02.val.signs[9]'(by decide +kernel)) 6 := by decide +kernel

def row1029 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5864343/10000000), (6703859/5000000), (8869387/5000000)⟩],
    .empty⟩

theorem checked1029 : row1029.check Seed.band02.val.rho (Seed.band02.val.signs[9]'(by decide +kernel)) 7 := by decide +kernel

def row1030 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5831251/10000000), (1315711/1000000), (17668899/10000000)⟩,
     ⟨(3952963/10000000), (7866003/10000000), (1052077/1000000)⟩],
    .empty⟩

theorem checked1030 : row1030.check Seed.band02.val.rho (Seed.band02.val.signs[9]'(by decide +kernel)) 8 := by decide +kernel

def row1031 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5832001/10000000), (6474771/5000000), (8815403/5000000)⟩,
     ⟨(3941859/10000000), (1548511/2000000), (655387/625000)⟩],
    .empty⟩

theorem checked1031 : row1031.check Seed.band02.val.rho (Seed.band02.val.signs[9]'(by decide +kernel)) 9 := by decide +kernel

def row1032 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1457631/2500000), (12742407/10000000), (17586277/10000000)⟩,
     ⟨(3929659/10000000), (1523771/2000000), (10447983/10000000)⟩],
    .empty⟩

theorem checked1032 : row1032.check Seed.band02.val.rho (Seed.band02.val.signs[9]'(by decide +kernel)) 10 := by decide +kernel

def row1033 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5801557/10000000), (12511763/10000000), (4377221/2500000)⟩,
     ⟨(3915871/10000000), (7492577/10000000), (41613/40000)⟩],
    .empty⟩

theorem checked1033 : row1033.check Seed.band02.val.rho (Seed.band02.val.signs[9]'(by decide +kernel)) 11 := by decide +kernel

def row1034 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1159119/2000000), (12314069/10000000), (17451891/10000000)⟩,
     ⟨(3902723/10000000), (7368631/10000000), (10362737/10000000)⟩],
    .empty⟩

theorem checked1034 : row1034.check Seed.band02.val.rho (Seed.band02.val.signs[9]'(by decide +kernel)) 12 := by decide +kernel

def row1035 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2870527/5000000), (302921/250000), (3448623/2000000)⟩,
     ⟨(1932651/5000000), (3619531/5000000), (2555071/2500000)⟩],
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

end Sharp.Step15.Projection
