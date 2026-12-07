module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1022 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4582877/10000000), (2891719/2000000), (8724783/5000000)⟩],
    .empty⟩

theorem checked1022 : row1022.check Seed.band02.val.rho (Seed.band02.val.signs[9]'(by decide +kernel)) 0 := by decide +kernel

def row1023 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4596141/10000000), (3581777/2500000), (17463193/10000000)⟩],
    .empty⟩

theorem checked1023 : row1023.check Seed.band02.val.rho (Seed.band02.val.signs[9]'(by decide +kernel)) 1 := by decide +kernel

def row1024 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4607707/10000000), (7059253/5000000), (1746927/1000000)⟩],
    .empty⟩

theorem checked1024 : row1024.check Seed.band02.val.rho (Seed.band02.val.signs[9]'(by decide +kernel)) 2 := by decide +kernel

def row1025 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2300013/5000000), (3471099/2500000), (4361151/2500000)⟩],
    .empty⟩

theorem checked1025 : row1025.check Seed.band02.val.rho (Seed.band02.val.signs[9]'(by decide +kernel)) 3 := by decide +kernel

def row1026 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2304033/5000000), (1367587/1000000), (2179501/1250000)⟩],
    .empty⟩

theorem checked1026 : row1026.check Seed.band02.val.rho (Seed.band02.val.signs[9]'(by decide +kernel)) 4 := by decide +kernel

def row1027 : ProjectionRecord :=
  ⟨.defect,
    [⟨(461429/1000000), (336687/250000), (17420179/10000000)⟩],
    .empty⟩

theorem checked1027 : row1027.check Seed.band02.val.rho (Seed.band02.val.signs[9]'(by decide +kernel)) 5 := by decide +kernel

def row1028 : ProjectionRecord :=
  ⟨.defect,
    [⟨(461867/1000000), (2651857/2000000), (17397227/10000000)⟩],
    .empty⟩

theorem checked1028 : row1028.check Seed.band02.val.rho (Seed.band02.val.signs[9]'(by decide +kernel)) 6 := by decide +kernel

def row1029 : ProjectionRecord :=
  ⟨.defect,
    [⟨(919443/2000000), (2603239/2000000), (8667919/5000000)⟩],
    .empty⟩

theorem checked1029 : row1029.check Seed.band02.val.rho (Seed.band02.val.signs[9]'(by decide +kernel)) 7 := by decide +kernel

def row1030 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2298921/5000000), (12808547/10000000), (17299099/10000000)⟩],
    .empty⟩

theorem checked1030 : row1030.check Seed.band02.val.rho (Seed.band02.val.signs[9]'(by decide +kernel)) 8 := by decide +kernel

def row1031 : ProjectionRecord :=
  ⟨.defect,
    [⟨(459657/1000000), (2520689/2000000), (17255571/10000000)⟩],
    .empty⟩

theorem checked1031 : row1031.check Seed.band02.val.rho (Seed.band02.val.signs[9]'(by decide +kernel)) 9 := by decide +kernel

def row1032 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1148347/2500000), (12405353/10000000), (4301343/2500000)⟩],
    .empty⟩

theorem checked1032 : row1032.check Seed.band02.val.rho (Seed.band02.val.signs[9]'(by decide +kernel)) 10 := by decide +kernel

def row1033 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4571107/10000000), (12183351/10000000), (2140791/1250000)⟩],
    .empty⟩

theorem checked1033 : row1033.check Seed.band02.val.rho (Seed.band02.val.signs[9]'(by decide +kernel)) 11 := by decide +kernel

def row1034 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4564097/10000000), (374563/312500), (17063193/10000000)⟩],
    .empty⟩

theorem checked1034 : row1034.check Seed.band02.val.rho (Seed.band02.val.signs[9]'(by decide +kernel)) 12 := by decide +kernel

def row1035 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4494041/10000000), (11756919/10000000), (16816071/10000000)⟩],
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

end Sharp.Eighteen.Projection
