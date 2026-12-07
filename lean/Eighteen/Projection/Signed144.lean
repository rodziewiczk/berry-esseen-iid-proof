module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2016 : ProjectionRecord :=
  ⟨.defect,
    [⟨(159709/400000), (1954551/1250000), (3371061/2500000)⟩],
    .empty⟩

theorem checked2016 : row2016.check Seed.band04.val.rho (Seed.band04.val.signs[16]'(by decide +kernel)) 0 := by decide +kernel

def row2017 : ProjectionRecord :=
  ⟨.defect,
    [⟨(249017/625000), (15492451/10000000), (13679719/10000000)⟩],
    .empty⟩

theorem checked2017 : row2017.check Seed.band04.val.rho (Seed.band04.val.signs[16]'(by decide +kernel)) 1 := by decide +kernel

def row2018 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3915797/10000000), (7581207/5000000), (6913711/5000000)⟩],
    .empty⟩

theorem checked2018 : row2018.check Seed.band04.val.rho (Seed.band04.val.signs[16]'(by decide +kernel)) 2 := by decide +kernel

def row2019 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1923087/5000000), (7414599/5000000), (13955069/10000000)⟩],
    .empty⟩

theorem checked2019 : row2019.check Seed.band04.val.rho (Seed.band04.val.signs[16]'(by decide +kernel)) 3 := by decide +kernel

def row2020 : ProjectionRecord :=
  ⟨.defect,
    [⟨(948741/2500000), (7259659/5000000), (14089363/10000000)⟩],
    .empty⟩

theorem checked2020 : row2020.check Seed.band04.val.rho (Seed.band04.val.signs[16]'(by decide +kernel)) 4 := by decide +kernel

def row2021 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3723639/10000000), (2836143/2000000), (14176973/10000000)⟩],
    .empty⟩

theorem checked2021 : row2021.check Seed.band04.val.rho (Seed.band04.val.signs[16]'(by decide +kernel)) 5 := by decide +kernel

def row2022 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3746613/10000000), (13859451/10000000), (1782199/1250000)⟩],
    .empty⟩

theorem checked2022 : row2022.check Seed.band04.val.rho (Seed.band04.val.signs[16]'(by decide +kernel)) 6 := by decide +kernel

def row2023 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11923/31250), (136673/100000), (7230527/5000000)⟩],
    .empty⟩

theorem checked2023 : row2023.check Seed.band04.val.rho (Seed.band04.val.signs[16]'(by decide +kernel)) 7 := by decide +kernel

def row2024 : ProjectionRecord :=
  ⟨.defect,
    [⟨(776773/2000000), (13498863/10000000), (14684039/10000000)⟩],
    .empty⟩

theorem checked2024 : row2024.check Seed.band04.val.rho (Seed.band04.val.signs[16]'(by decide +kernel)) 8 := by decide +kernel

def row2025 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3948203/10000000), (13321251/10000000), (7443649/5000000)⟩],
    .empty⟩

theorem checked2025 : row2025.check Seed.band04.val.rho (Seed.band04.val.signs[16]'(by decide +kernel)) 9 := by decide +kernel

def row2026 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2004083/5000000), (13134819/10000000), (301421/200000)⟩],
    .empty⟩

theorem checked2026 : row2026.check Seed.band04.val.rho (Seed.band04.val.signs[16]'(by decide +kernel)) 10 := by decide +kernel

def row2027 : ProjectionRecord :=
  ⟨.defect,
    [⟨(126389/312500), (201767/156250), (15211437/10000000)⟩],
    .empty⟩

theorem checked2027 : row2027.check Seed.band04.val.rho (Seed.band04.val.signs[16]'(by decide +kernel)) 11 := by decide +kernel

def row2028 : ProjectionRecord :=
  ⟨.defect,
    [⟨(511941/1250000), (6355051/5000000), (7679139/5000000)⟩],
    .empty⟩

theorem checked2028 : row2028.check Seed.band04.val.rho (Seed.band04.val.signs[16]'(by decide +kernel)) 12 := by decide +kernel

def row2029 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(4100841/10000000), (1562619/1250000), (7666909/5000000)⟩],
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

end Sharp.Eighteen.Projection
