module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1022 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1065709/2000000), (3669189/2500000), (17654657/10000000)⟩],
    .empty⟩

theorem checked1022 : row1022.check Seed.band02.val.rho (Seed.band02.val.signs[9]'(by decide +kernel)) 0 := by decide +kernel

def row1023 : ProjectionRecord :=
  ⟨.defect,
    [⟨(333969/625000), (14544731/10000000), (4416769/2500000)⟩],
    .empty⟩

theorem checked1023 : row1023.check Seed.band02.val.rho (Seed.band02.val.signs[9]'(by decide +kernel)) 1 := by decide +kernel

def row1024 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5356547/10000000), (14335887/10000000), (17671983/10000000)⟩],
    .empty⟩

theorem checked1024 : row1024.check Seed.band02.val.rho (Seed.band02.val.signs[9]'(by decide +kernel)) 2 := by decide +kernel

def row1025 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5345253/10000000), (14098609/10000000), (220543/125000)⟩],
    .empty⟩

theorem checked1025 : row1025.check Seed.band02.val.rho (Seed.band02.val.signs[9]'(by decide +kernel)) 3 := by decide +kernel

def row1026 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5354319/10000000), (13889841/10000000), (3526753/2000000)⟩],
    .empty⟩

theorem checked1026 : row1026.check Seed.band02.val.rho (Seed.band02.val.signs[9]'(by decide +kernel)) 4 := by decide +kernel

def row1027 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1072267/2000000), (3420301/2500000), (17616893/10000000)⟩],
    .empty⟩

theorem checked1027 : row1027.check Seed.band02.val.rho (Seed.band02.val.signs[9]'(by decide +kernel)) 5 := by decide +kernel

def row1028 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5366271/10000000), (6736379/5000000), (17592937/10000000)⟩],
    .empty⟩

theorem checked1028 : row1028.check Seed.band02.val.rho (Seed.band02.val.signs[9]'(by decide +kernel)) 6 := by decide +kernel

def row1029 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5337953/10000000), (661237/500000), (17526277/10000000)⟩],
    .empty⟩

theorem checked1029 : row1029.check Seed.band02.val.rho (Seed.band02.val.signs[9]'(by decide +kernel)) 7 := by decide +kernel

def row1030 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5338651/10000000), (1301683/1000000), (17488623/10000000)⟩],
    .empty⟩

theorem checked1030 : row1030.check Seed.band02.val.rho (Seed.band02.val.signs[9]'(by decide +kernel)) 8 := by decide +kernel

def row1031 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5337203/10000000), (12809289/10000000), (17444217/10000000)⟩],
    .empty⟩

theorem checked1031 : row1031.check Seed.band02.val.rho (Seed.band02.val.signs[9]'(by decide +kernel)) 9 := by decide +kernel

def row1032 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5333599/10000000), (12604271/10000000), (695727/400000)⟩],
    .empty⟩

theorem checked1032 : row1032.check Seed.band02.val.rho (Seed.band02.val.signs[9]'(by decide +kernel)) 10 := by decide +kernel

def row1033 : ProjectionRecord :=
  ⟨.defect,
    [⟨(132647/250000), (12379183/10000000), (8655347/5000000)⟩],
    .empty⟩

theorem checked1033 : row1033.check Seed.band02.val.rho (Seed.band02.val.signs[9]'(by decide +kernel)) 11 := by decide +kernel

def row1034 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(5297949/10000000), (12181529/10000000), (8623397/5000000)⟩],
    .empty⟩

theorem checked1034 : row1034.check Seed.band02.val.rho (Seed.band02.val.signs[9]'(by decide +kernel)) 12 := by decide +kernel

def row1035 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(2607413/5000000), (2389531/2000000), (16995449/10000000)⟩],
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

end Sharp.Step16.Projection
