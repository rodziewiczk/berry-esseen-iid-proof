module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1092 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4080357/10000000), (14365333/10000000), (6683971/5000000)⟩],
    .empty⟩

theorem checked1092 : row1092.check Seed.band02.val.rho (Seed.band02.val.signs[14]'(by decide +kernel)) 0 := by decide +kernel

def row1093 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1013377/2500000), (1779129/1250000), (67213/50000)⟩],
    .empty⟩

theorem checked1093 : row1093.check Seed.band02.val.rho (Seed.band02.val.signs[14]'(by decide +kernel)) 1 := by decide +kernel

def row1094 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1000529/2500000), (3500483/2500000), (6754131/5000000)⟩],
    .empty⟩

theorem checked1094 : row1094.check Seed.band02.val.rho (Seed.band02.val.signs[14]'(by decide +kernel)) 2 := by decide +kernel

def row1095 : ProjectionRecord :=
  ⟨.defect,
    [⟨(246909/625000), (6884999/5000000), (13564969/10000000)⟩],
    .empty⟩

theorem checked1095 : row1095.check Seed.band02.val.rho (Seed.band02.val.signs[14]'(by decide +kernel)) 3 := by decide +kernel

def row1096 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1959863/5000000), (338433/250000), (13612771/10000000)⟩],
    .empty⟩

theorem checked1096 : row1096.check Seed.band02.val.rho (Seed.band02.val.signs[14]'(by decide +kernel)) 4 := by decide +kernel

def row1097 : ProjectionRecord :=
  ⟨.defect,
    [⟨(983151/2500000), (2660797/2000000), (13651733/10000000)⟩],
    .empty⟩

theorem checked1097 : row1097.check Seed.band02.val.rho (Seed.band02.val.signs[14]'(by decide +kernel)) 5 := by decide +kernel

def row1098 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3943639/10000000), (3267521/2500000), (6840963/5000000)⟩],
    .empty⟩

theorem checked1098 : row1098.check Seed.band02.val.rho (Seed.band02.val.signs[14]'(by decide +kernel)) 6 := by decide +kernel

def row1099 : ProjectionRecord :=
  ⟨.defect,
    [⟨(123523/312500), (12835707/10000000), (13703433/10000000)⟩],
    .empty⟩

theorem checked1099 : row1099.check Seed.band02.val.rho (Seed.band02.val.signs[14]'(by decide +kernel)) 7 := by decide +kernel

def row1100 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3959811/10000000), (12600947/10000000), (13716343/10000000)⟩],
    .empty⟩

theorem checked1100 : row1100.check Seed.band02.val.rho (Seed.band02.val.signs[14]'(by decide +kernel)) 8 := by decide +kernel

def row1101 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3964793/10000000), (1236711/1000000), (6860381/5000000)⟩,
     ⟨(593437/2500000), (1611609/2500000), (1953323/2500000)⟩],
    .empty⟩

theorem checked1101 : row1101.check Seed.band02.val.rho (Seed.band02.val.signs[14]'(by decide +kernel)) 9 := by decide +kernel

def row1102 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1995603/5000000), (6089953/5000000), (1376167/1000000)⟩,
     ⟨(119207/500000), (3171401/5000000), (1564583/2000000)⟩],
    .empty⟩

theorem checked1102 : row1102.check Seed.band02.val.rho (Seed.band02.val.signs[14]'(by decide +kernel)) 10 := by decide +kernel

def row1103 : ProjectionRecord :=
  ⟨.defect,
    [⟨(806209/2000000), (3013819/2500000), (6937207/5000000)⟩,
     ⟨(600989/2500000), (1563511/2500000), (61312/78125)⟩],
    .empty⟩

theorem checked1103 : row1103.check Seed.band02.val.rho (Seed.band02.val.signs[14]'(by decide +kernel)) 11 := by decide +kernel

def row1104 : ProjectionRecord :=
  ⟨.defect,
    [⟨(50411/125000), (1485047/1250000), (13935129/10000000)⟩,
     ⟨(1210859/5000000), (48137/78125), (7861589/10000000)⟩],
    .empty⟩

theorem checked1104 : row1104.check Seed.band02.val.rho (Seed.band02.val.signs[14]'(by decide +kernel)) 12 := by decide +kernel

def row1105 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(4040361/10000000), (5874559/5000000), (13925991/10000000)⟩],
    .empty⟩

theorem checked1105 : row1105.check Seed.band02.val.rho (Seed.band02.val.signs[14]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed078 : SignedCertificate Seed.band02.val.rho
    (Seed.band02.val.signs[14]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row1092, checked1092⟩
  | ⟨1, _⟩ => ⟨row1093, checked1093⟩
  | ⟨2, _⟩ => ⟨row1094, checked1094⟩
  | ⟨3, _⟩ => ⟨row1095, checked1095⟩
  | ⟨4, _⟩ => ⟨row1096, checked1096⟩
  | ⟨5, _⟩ => ⟨row1097, checked1097⟩
  | ⟨6, _⟩ => ⟨row1098, checked1098⟩
  | ⟨7, _⟩ => ⟨row1099, checked1099⟩
  | ⟨8, _⟩ => ⟨row1100, checked1100⟩
  | ⟨9, _⟩ => ⟨row1101, checked1101⟩
  | ⟨10, _⟩ => ⟨row1102, checked1102⟩
  | ⟨11, _⟩ => ⟨row1103, checked1103⟩
  | ⟨12, _⟩ => ⟨row1104, checked1104⟩
  | ⟨13, _⟩ => ⟨row1105, checked1105⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step15.Projection
