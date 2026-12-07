module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1092 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1579677/5000000), (13984497/10000000), (3244029/2500000)⟩],
    .empty⟩

theorem checked1092 : row1092.check Seed.band02.val.rho (Seed.band02.val.signs[14]'(by decide +kernel)) 0 := by decide +kernel

def row1093 : ProjectionRecord :=
  ⟨.defect,
    [⟨(627433/2000000), (6926433/5000000), (13053659/10000000)⟩],
    .empty⟩

theorem checked1093 : row1093.check Seed.band02.val.rho (Seed.band02.val.signs[14]'(by decide +kernel)) 1 := by decide +kernel

def row1094 : ProjectionRecord :=
  ⟨.defect,
    [⟨(773661/2500000), (13621299/10000000), (13122121/10000000)⟩],
    .empty⟩

theorem checked1094 : row1094.check Seed.band02.val.rho (Seed.band02.val.signs[14]'(by decide +kernel)) 2 := by decide +kernel

def row1095 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3051987/10000000), (209201/156250), (2636307/2000000)⟩],
    .empty⟩

theorem checked1095 : row1095.check Seed.band02.val.rho (Seed.band02.val.signs[14]'(by decide +kernel)) 3 := by decide +kernel

def row1096 : ProjectionRecord :=
  ⟨.defect,
    [⟨(47283/156250), (263113/200000), (826997/625000)⟩],
    .empty⟩

theorem checked1096 : row1096.check Seed.band02.val.rho (Seed.band02.val.signs[14]'(by decide +kernel)) 4 := by decide +kernel

def row1097 : ProjectionRecord :=
  ⟨.defect,
    [⟨(303689/1000000), (3230437/2500000), (13273431/10000000)⟩],
    .empty⟩

theorem checked1097 : row1097.check Seed.band02.val.rho (Seed.band02.val.signs[14]'(by decide +kernel)) 5 := by decide +kernel

def row1098 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3046139/10000000), (50749/40000), (6653021/5000000)⟩],
    .empty⟩

theorem checked1098 : row1098.check Seed.band02.val.rho (Seed.band02.val.signs[14]'(by decide +kernel)) 6 := by decide +kernel

def row1099 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3053783/10000000), (1556531/1250000), (13329867/10000000)⟩],
    .empty⟩

theorem checked1099 : row1099.check Seed.band02.val.rho (Seed.band02.val.signs[14]'(by decide +kernel)) 7 := by decide +kernel

def row1100 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12239/40000), (12216837/10000000), (13344991/10000000)⟩],
    .empty⟩

theorem checked1100 : row1100.check Seed.band02.val.rho (Seed.band02.val.signs[14]'(by decide +kernel)) 8 := by decide +kernel

def row1101 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3063983/10000000), (11982339/10000000), (83447/62500)⟩],
    .empty⟩

theorem checked1101 : row1101.check Seed.band02.val.rho (Seed.band02.val.signs[14]'(by decide +kernel)) 9 := by decide +kernel

def row1102 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3085741/10000000), (2358981/2000000), (13394731/10000000)⟩],
    .empty⟩

theorem checked1102 : row1102.check Seed.band02.val.rho (Seed.band02.val.signs[14]'(by decide +kernel)) 10 := by decide +kernel

def row1103 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1559281/5000000), (11670811/10000000), (1688623/1250000)⟩],
    .empty⟩

theorem checked1103 : row1103.check Seed.band02.val.rho (Seed.band02.val.signs[14]'(by decide +kernel)) 11 := by decide +kernel

def row1104 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3125801/10000000), (11510037/10000000), (169733/125000)⟩],
    .empty⟩

theorem checked1104 : row1104.check Seed.band02.val.rho (Seed.band02.val.signs[14]'(by decide +kernel)) 12 := by decide +kernel

def row1105 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(1565919/5000000), (11383481/10000000), (3392399/2500000)⟩],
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

end Sharp.Eighteen.Projection
