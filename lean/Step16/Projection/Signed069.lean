module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row966 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6891769/10000000), (7313589/5000000), (21207839/10000000)⟩],
    .empty⟩

theorem checked966 : row966.check Seed.band02.val.rho (Seed.band02.val.signs[5]'(by decide +kernel)) 0 := by decide +kernel

def row967 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3449289/5000000), (727601/500000), (132363/62500)⟩],
    .empty⟩

theorem checked967 : row967.check Seed.band02.val.rho (Seed.band02.val.signs[5]'(by decide +kernel)) 1 := by decide +kernel

def row968 : ProjectionRecord :=
  ⟨.defect,
    [⟨(431497/625000), (7197383/5000000), (264301/125000)⟩],
    .empty⟩

theorem checked968 : row968.check Seed.band02.val.rho (Seed.band02.val.signs[5]'(by decide +kernel)) 2 := by decide +kernel

def row969 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3438369/5000000), (7099981/5000000), (10536491/5000000)⟩],
    .empty⟩

theorem checked969 : row969.check Seed.band02.val.rho (Seed.band02.val.signs[5]'(by decide +kernel)) 3 := by decide +kernel

def row970 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6879219/10000000), (7021627/5000000), (10515393/5000000)⟩],
    .empty⟩

theorem checked970 : row970.check Seed.band02.val.rho (Seed.band02.val.signs[5]'(by decide +kernel)) 4 := by decide +kernel

def row971 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1376049/2000000), (13886837/10000000), (1311533/625000)⟩],
    .empty⟩

theorem checked971 : row971.check Seed.band02.val.rho (Seed.band02.val.signs[5]'(by decide +kernel)) 5 := by decide +kernel

def row972 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1375963/2000000), (2746147/2000000), (5233567/2500000)⟩],
    .empty⟩

theorem checked972 : row972.check Seed.band02.val.rho (Seed.band02.val.signs[5]'(by decide +kernel)) 6 := by decide +kernel

def row973 : ProjectionRecord :=
  ⟨.defect,
    [⟨(856997/1250000), (13548359/10000000), (2085709/1000000)⟩],
    .empty⟩

theorem checked973 : row973.check Seed.band02.val.rho (Seed.band02.val.signs[5]'(by decide +kernel)) 7 := by decide +kernel

def row974 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6852631/10000000), (6696491/5000000), (5199767/2500000)⟩],
    .empty⟩

theorem checked974 : row974.check Seed.band02.val.rho (Seed.band02.val.signs[5]'(by decide +kernel)) 8 := by decide +kernel

def row975 : ProjectionRecord :=
  ⟨.defect,
    [⟨(684783/1000000), (13241933/10000000), (20737223/10000000)⟩],
    .empty⟩

theorem checked975 : row975.check Seed.band02.val.rho (Seed.band02.val.signs[5]'(by decide +kernel)) 9 := by decide +kernel

def row976 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1702981/2500000), (1305927/1000000), (2580093/1250000)⟩],
    .empty⟩

theorem checked976 : row976.check Seed.band02.val.rho (Seed.band02.val.signs[5]'(by decide +kernel)) 10 := by decide +kernel

def row977 : ProjectionRecord :=
  ⟨.defect,
    [⟨(272169/400000), (1613927/1250000), (20571499/10000000)⟩],
    .empty⟩

theorem checked977 : row977.check Seed.band02.val.rho (Seed.band02.val.signs[5]'(by decide +kernel)) 11 := by decide +kernel

def row978 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1698453/2500000), (6381959/5000000), (20494697/10000000)⟩],
    .empty⟩

theorem checked978 : row978.check Seed.band02.val.rho (Seed.band02.val.signs[5]'(by decide +kernel)) 12 := by decide +kernel

def row979 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6702259/10000000), (12591783/10000000), (20212763/10000000)⟩],
    .empty⟩

theorem checked979 : row979.check Seed.band02.val.rho (Seed.band02.val.signs[5]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed069 : SignedCertificate Seed.band02.val.rho
    (Seed.band02.val.signs[5]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row966, checked966⟩
  | ⟨1, _⟩ => ⟨row967, checked967⟩
  | ⟨2, _⟩ => ⟨row968, checked968⟩
  | ⟨3, _⟩ => ⟨row969, checked969⟩
  | ⟨4, _⟩ => ⟨row970, checked970⟩
  | ⟨5, _⟩ => ⟨row971, checked971⟩
  | ⟨6, _⟩ => ⟨row972, checked972⟩
  | ⟨7, _⟩ => ⟨row973, checked973⟩
  | ⟨8, _⟩ => ⟨row974, checked974⟩
  | ⟨9, _⟩ => ⟨row975, checked975⟩
  | ⟨10, _⟩ => ⟨row976, checked976⟩
  | ⟨11, _⟩ => ⟨row977, checked977⟩
  | ⟨12, _⟩ => ⟨row978, checked978⟩
  | ⟨13, _⟩ => ⟨row979, checked979⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step16.Projection
