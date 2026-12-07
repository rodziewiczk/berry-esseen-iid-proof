module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2016 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8054/15625), (16045993/10000000), (2784163/2000000)⟩],
    .empty⟩

theorem checked2016 : row2016.check Seed.band04.val.rho (Seed.band04.val.signs[16]'(by decide +kernel)) 0 := by decide +kernel

def row2017 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5148237/10000000), (7950187/5000000), (353107/250000)⟩],
    .empty⟩

theorem checked2017 : row2017.check Seed.band04.val.rho (Seed.band04.val.signs[16]'(by decide +kernel)) 1 := by decide +kernel

def row2018 : ProjectionRecord :=
  ⟨.defect,
    [⟨(506579/1000000), (15570939/10000000), (14275593/10000000)⟩],
    .empty⟩

theorem checked2018 : row2018.check Seed.band04.val.rho (Seed.band04.val.signs[16]'(by decide +kernel)) 2 := by decide +kernel

def row2019 : ProjectionRecord :=
  ⟨.defect,
    [⟨(498191/1000000), (15238427/10000000), (7203723/5000000)⟩],
    .empty⟩

theorem checked2019 : row2019.check Seed.band04.val.rho (Seed.band04.val.signs[16]'(by decide +kernel)) 3 := by decide +kernel

def row2020 : ProjectionRecord :=
  ⟨.defect,
    [⟨(246273/500000), (14934159/10000000), (14551337/10000000)⟩],
    .empty⟩

theorem checked2020 : row2020.check Seed.band04.val.rho (Seed.band04.val.signs[16]'(by decide +kernel)) 4 := by decide +kernel

def row2021 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2419717/5000000), (456139/312500), (14644261/10000000)⟩],
    .empty⟩

theorem checked2021 : row2021.check Seed.band04.val.rho (Seed.band04.val.signs[16]'(by decide +kernel)) 5 := by decide +kernel

def row2022 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4882581/10000000), (7137909/5000000), (184131/125000)⟩],
    .empty⟩

theorem checked2022 : row2022.check Seed.band04.val.rho (Seed.band04.val.signs[16]'(by decide +kernel)) 6 := by decide +kernel

def row2023 : ProjectionRecord :=
  ⟨.defect,
    [⟨(621219/1250000), (704249/500000), (7470641/5000000)⟩],
    .empty⟩

theorem checked2023 : row2023.check Seed.band04.val.rho (Seed.band04.val.signs[16]'(by decide +kernel)) 7 := by decide +kernel

def row2024 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1011381/2000000), (13918469/10000000), (3034619/2000000)⟩],
    .empty⟩

theorem checked2024 : row2024.check Seed.band04.val.rho (Seed.band04.val.signs[16]'(by decide +kernel)) 8 := by decide +kernel

def row2025 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1284961/2500000), (2748577/2000000), (7693833/5000000)⟩,
     ⟨(2932039/10000000), (3510079/5000000), (4276237/5000000)⟩],
    .empty⟩

theorem checked2025 : row2025.check Seed.band04.val.rho (Seed.band04.val.signs[16]'(by decide +kernel)) 9 := by decide +kernel

def row2026 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2609083/5000000), (847409/625000), (15584721/10000000)⟩,
     ⟨(2963491/10000000), (1720869/2500000), (8581643/10000000)⟩],
    .empty⟩

theorem checked2026 : row2026.check Seed.band04.val.rho (Seed.band04.val.signs[16]'(by decide +kernel)) 10 := by decide +kernel

def row2027 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5291507/10000000), (13365781/10000000), (15764023/10000000)⟩,
     ⟨(2992159/10000000), (6744663/10000000), (343993/400000)⟩],
    .empty⟩

theorem checked2027 : row2027.check Seed.band04.val.rho (Seed.band04.val.signs[16]'(by decide +kernel)) 11 := by decide +kernel

def row2028 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2679771/5000000), (3291239/2500000), (3981343/2500000)⟩,
     ⟨(150897/500000), (3302009/5000000), (2151709/2500000)⟩],
    .empty⟩

theorem checked2028 : row2028.check Seed.band04.val.rho (Seed.band04.val.signs[16]'(by decide +kernel)) 12 := by decide +kernel

def row2029 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(535083/1000000), (12924479/10000000), (15912029/10000000)⟩],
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

end Sharp.Step15.Projection
