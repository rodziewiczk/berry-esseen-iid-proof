module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2016 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4312981/10000000), (7873091/5000000), (680041/500000)⟩],
    .empty⟩

theorem checked2016 : row2016.check Seed.band04.val.rho (Seed.band04.val.signs[16]'(by decide +kernel)) 0 := by decide +kernel

def row2017 : ProjectionRecord :=
  ⟨.defect,
    [⟨(861057/2000000), (15603161/10000000), (862267/625000)⟩],
    .empty⟩

theorem checked2017 : row2017.check Seed.band04.val.rho (Seed.band04.val.signs[16]'(by decide +kernel)) 1 := by decide +kernel

def row2018 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4232649/10000000), (1909153/1250000), (1394257/1000000)⟩],
    .empty⟩

theorem checked2018 : row2018.check Seed.band04.val.rho (Seed.band04.val.signs[16]'(by decide +kernel)) 2 := by decide +kernel

def row2019 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4158783/10000000), (7470067/5000000), (3517217/2500000)⟩],
    .empty⟩

theorem checked2019 : row2019.check Seed.band04.val.rho (Seed.band04.val.signs[16]'(by decide +kernel)) 3 := by decide +kernel

def row2020 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4105717/10000000), (3657947/2500000), (110963/78125)⟩],
    .empty⟩

theorem checked2020 : row2020.check Seed.band04.val.rho (Seed.band04.val.signs[16]'(by decide +kernel)) 4 := by decide +kernel

def row2021 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4030023/10000000), (7146681/5000000), (7144817/5000000)⟩],
    .empty⟩

theorem checked2021 : row2021.check Seed.band04.val.rho (Seed.band04.val.signs[16]'(by decide +kernel)) 5 := by decide +kernel

def row2022 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1013437/2500000), (3493053/2500000), (2873803/2000000)⟩],
    .empty⟩

theorem checked2022 : row2022.check Seed.band04.val.rho (Seed.band04.val.signs[16]'(by decide +kernel)) 6 := by decide +kernel

def row2023 : ProjectionRecord :=
  ⟨.defect,
    [⟨(128961/312500), (13780377/10000000), (7285741/5000000)⟩],
    .empty⟩

theorem checked2023 : row2023.check Seed.band04.val.rho (Seed.band04.val.signs[16]'(by decide +kernel)) 7 := by decide +kernel

def row2024 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4199489/10000000), (544497/400000), (14793673/10000000)⟩],
    .empty⟩

theorem checked2024 : row2024.check Seed.band04.val.rho (Seed.band04.val.signs[16]'(by decide +kernel)) 8 := by decide +kernel

def row2025 : ProjectionRecord :=
  ⟨.defect,
    [⟨(853561/2000000), (2687061/2000000), (7498101/5000000)⟩],
    .empty⟩

theorem checked2025 : row2025.check Seed.band04.val.rho (Seed.band04.val.signs[16]'(by decide +kernel)) 9 := by decide +kernel

def row2026 : ProjectionRecord :=
  ⟨.defect,
    [⟨(108287/250000), (1324937/1000000), (3794821/2500000)⟩],
    .empty⟩

theorem checked2026 : row2026.check Seed.band04.val.rho (Seed.band04.val.signs[16]'(by decide +kernel)) 10 := by decide +kernel

def row2027 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4368753/10000000), (13026747/10000000), (478679/312500)⟩],
    .empty⟩

theorem checked2027 : row2027.check Seed.band04.val.rho (Seed.band04.val.signs[16]'(by decide +kernel)) 11 := by decide +kernel

def row2028 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(1105751/2500000), (6412127/5000000), (15464019/10000000)⟩],
    .empty⟩

theorem checked2028 : row2028.check Seed.band04.val.rho (Seed.band04.val.signs[16]'(by decide +kernel)) 12 := by decide +kernel

def row2029 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(4428713/10000000), (12614119/10000000), (3859889/2500000)⟩],
    .empty⟩

theorem checked2029 : row2029.check Seed.band04.val.rho (Seed.band04.val.signs[16]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed144 : SignedCertificate Seed.band04.val.rho
    (Seed.band04.val.signs[16]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row2016, checked2016⟩
  | ⟨1, _⟩ => ⟨row2017, checked2017⟩
  | ⟨2, _⟩ => ⟨row2018, checked2018⟩
  | ⟨3, _⟩ => ⟨row2019, checked2019⟩
  | ⟨4, _⟩ => ⟨row2020, checked2020⟩
  | ⟨5, _⟩ => ⟨row2021, checked2021⟩
  | ⟨6, _⟩ => ⟨row2022, checked2022⟩
  | ⟨7, _⟩ => ⟨row2023, checked2023⟩
  | ⟨8, _⟩ => ⟨row2024, checked2024⟩
  | ⟨9, _⟩ => ⟨row2025, checked2025⟩
  | ⟨10, _⟩ => ⟨row2026, checked2026⟩
  | ⟨11, _⟩ => ⟨row2027, checked2027⟩
  | ⟨12, _⟩ => ⟨row2028, checked2028⟩
  | ⟨13, _⟩ => ⟨row2029, checked2029⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Seventeen.Projection
