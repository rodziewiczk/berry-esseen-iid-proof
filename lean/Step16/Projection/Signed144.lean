module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2016 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2348733/5000000), (15886933/10000000), (1719037/1250000)⟩],
    .empty⟩

theorem checked2016 : row2016.check Seed.band04.val.rho (Seed.band04.val.signs[16]'(by decide +kernel)) 0 := by decide +kernel

def row2017 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1172409/2500000), (15740071/10000000), (558237/400000)⟩],
    .empty⟩

theorem checked2017 : row2017.check Seed.band04.val.rho (Seed.band04.val.signs[16]'(by decide +kernel)) 1 := by decide +kernel

def row2018 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4612521/10000000), (15410517/10000000), (14109249/10000000)⟩],
    .empty⟩

theorem checked2018 : row2018.check Seed.band04.val.rho (Seed.band04.val.signs[16]'(by decide +kernel)) 2 := by decide +kernel

def row2019 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4534083/10000000), (7538923/5000000), (7121519/5000000)⟩],
    .empty⟩

theorem checked2019 : row2019.check Seed.band04.val.rho (Seed.band04.val.signs[16]'(by decide +kernel)) 3 := by decide +kernel

def row2020 : ProjectionRecord :=
  ⟨.defect,
    [⟨(139981/312500), (7385767/5000000), (3596731/2500000)⟩],
    .empty⟩

theorem checked2020 : row2020.check Seed.band04.val.rho (Seed.band04.val.signs[16]'(by decide +kernel)) 4 := by decide +kernel

def row2021 : ProjectionRecord :=
  ⟨.defect,
    [⟨(439941/1000000), (14433593/10000000), (14481631/10000000)⟩],
    .empty⟩

theorem checked2021 : row2021.check Seed.band04.val.rho (Seed.band04.val.signs[16]'(by decide +kernel)) 5 := by decide +kernel

def row2022 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1110061/2500000), (7056417/5000000), (14569641/10000000)⟩],
    .empty⟩

theorem checked2022 : row2022.check Seed.band04.val.rho (Seed.band04.val.signs[16]'(by decide +kernel)) 6 := by decide +kernel

def row2023 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4521663/10000000), (13921589/10000000), (7390951/5000000)⟩],
    .empty⟩

theorem checked2023 : row2023.check Seed.band04.val.rho (Seed.band04.val.signs[16]'(by decide +kernel)) 7 := by decide +kernel

def row2024 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4603081/10000000), (13754423/10000000), (7507443/5000000)⟩],
    .empty⟩

theorem checked2024 : row2024.check Seed.band04.val.rho (Seed.band04.val.signs[16]'(by decide +kernel)) 8 := by decide +kernel

def row2025 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2340279/5000000), (3394543/2500000), (304611/200000)⟩],
    .empty⟩

theorem checked2025 : row2025.check Seed.band04.val.rho (Seed.band04.val.signs[16]'(by decide +kernel)) 9 := by decide +kernel

def row2026 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4753719/10000000), (3348289/2500000), (7714309/5000000)⟩,
     ⟨(2709227/10000000), (1693649/2500000), (1053581/1250000)⟩],
    .empty⟩

theorem checked2026 : row2026.check Seed.band04.val.rho (Seed.band04.val.signs[16]'(by decide +kernel)) 10 := by decide +kernel

def row2027 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4822223/10000000), (3299929/2500000), (15608853/10000000)⟩,
     ⟨(2734861/10000000), (829529/1250000), (2110831/2500000)⟩],
    .empty⟩

theorem checked2027 : row2027.check Seed.band04.val.rho (Seed.band04.val.signs[16]'(by decide +kernel)) 11 := by decide +kernel

def row2028 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(2442883/5000000), (2599643/2000000), (7885529/5000000)⟩],
    .empty⟩

theorem checked2028 : row2028.check Seed.band04.val.rho (Seed.band04.val.signs[16]'(by decide +kernel)) 12 := by decide +kernel

def row2029 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(4879447/10000000), (12758931/10000000), (7879841/5000000)⟩],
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

end Sharp.Step16.Projection
