module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1134 : ProjectionRecord :=
  ⟨.defect,
    [⟨(64841/200000), (14327337/10000000), (11287401/10000000)⟩],
    .empty⟩

theorem checked1134 : row1134.check Seed.band02.val.rho (Seed.band02.val.signs[17]'(by decide +kernel)) 0 := by decide +kernel

def row1135 : ProjectionRecord :=
  ⟨.defect,
    [⟨(201473/625000), (568749/400000), (11381979/10000000)⟩],
    .empty⟩

theorem checked1135 : row1135.check Seed.band02.val.rho (Seed.band02.val.signs[17]'(by decide +kernel)) 1 := by decide +kernel

def row1136 : ProjectionRecord :=
  ⟨.defect,
    [⟨(640621/2000000), (14032479/10000000), (5753443/5000000)⟩],
    .empty⟩

theorem checked1136 : row1136.check Seed.band02.val.rho (Seed.band02.val.signs[17]'(by decide +kernel)) 2 := by decide +kernel

def row1137 : ProjectionRecord :=
  ⟨.defect,
    [⟨(631671/2000000), (3452191/2500000), (11585997/10000000)⟩],
    .empty⟩

theorem checked1137 : row1137.check Seed.band02.val.rho (Seed.band02.val.signs[17]'(by decide +kernel)) 3 := by decide +kernel

def row1138 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3122041/10000000), (13600603/10000000), (729337/625000)⟩],
    .empty⟩

theorem checked1138 : row1138.check Seed.band02.val.rho (Seed.band02.val.signs[17]'(by decide +kernel)) 4 := by decide +kernel

def row1139 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3107823/10000000), (842697/625000), (2958039/2500000)⟩],
    .empty⟩

theorem checked1139 : row1139.check Seed.band02.val.rho (Seed.band02.val.signs[17]'(by decide +kernel)) 5 := by decide +kernel

def row1140 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3093991/10000000), (2675557/2000000), (12003783/10000000)⟩],
    .empty⟩

theorem checked1140 : row1140.check Seed.band02.val.rho (Seed.band02.val.signs[17]'(by decide +kernel)) 6 := by decide +kernel

def row1141 : ProjectionRecord :=
  ⟨.defect,
    [⟨(769877/2500000), (1658521/1250000), (3042079/2500000)⟩],
    .empty⟩

theorem checked1141 : row1141.check Seed.band02.val.rho (Seed.band02.val.signs[17]'(by decide +kernel)) 7 := by decide +kernel

def row1142 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3064439/10000000), (13154391/10000000), (6162803/5000000)⟩,
     ⟨(466847/2500000), (167921/250000), (11521/16000)⟩],
    .empty⟩

theorem checked1142 : row1142.check Seed.band02.val.rho (Seed.band02.val.signs[17]'(by decide +kernel)) 8 := by decide +kernel

def row1143 : ProjectionRecord :=
  ⟨.defect,
    [⟨(60977/200000), (3259137/2500000), (12475517/10000000)⟩,
     ⟨(471647/2500000), (1655677/2500000), (3623841/5000000)⟩],
    .empty⟩

theorem checked1143 : row1143.check Seed.band02.val.rho (Seed.band02.val.signs[17]'(by decide +kernel)) 9 := by decide +kernel

def row1144 : ProjectionRecord :=
  ⟨.defect,
    [⟨(303281/1000000), (807171/625000), (12617927/10000000)⟩,
     ⟨(380493/2000000), (6527897/10000000), (72699/100000)⟩],
    .empty⟩

theorem checked1144 : row1144.check Seed.band02.val.rho (Seed.band02.val.signs[17]'(by decide +kernel)) 10 := by decide +kernel

def row1145 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3016391/10000000), (6394529/5000000), (6376363/5000000)⟩,
     ⟨(479413/2500000), (6432519/10000000), (910951/1250000)⟩],
    .empty⟩

theorem checked1145 : row1145.check Seed.band02.val.rho (Seed.band02.val.signs[17]'(by decide +kernel)) 11 := by decide +kernel

def row1146 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3044721/10000000), (12659621/10000000), (3219953/2500000)⟩,
     ⟨(966599/5000000), (79283/125000), (7310857/10000000)⟩],
    .empty⟩

theorem checked1146 : row1146.check Seed.band02.val.rho (Seed.band02.val.signs[17]'(by decide +kernel)) 12 := by decide +kernel

def row1147 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(1529479/5000000), (12526537/10000000), (12909639/10000000)⟩],
    .empty⟩

theorem checked1147 : row1147.check Seed.band02.val.rho (Seed.band02.val.signs[17]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed081 : SignedCertificate Seed.band02.val.rho
    (Seed.band02.val.signs[17]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row1134, checked1134⟩
  | ⟨1, _⟩ => ⟨row1135, checked1135⟩
  | ⟨2, _⟩ => ⟨row1136, checked1136⟩
  | ⟨3, _⟩ => ⟨row1137, checked1137⟩
  | ⟨4, _⟩ => ⟨row1138, checked1138⟩
  | ⟨5, _⟩ => ⟨row1139, checked1139⟩
  | ⟨6, _⟩ => ⟨row1140, checked1140⟩
  | ⟨7, _⟩ => ⟨row1141, checked1141⟩
  | ⟨8, _⟩ => ⟨row1142, checked1142⟩
  | ⟨9, _⟩ => ⟨row1143, checked1143⟩
  | ⟨10, _⟩ => ⟨row1144, checked1144⟩
  | ⟨11, _⟩ => ⟨row1145, checked1145⟩
  | ⟨12, _⟩ => ⟨row1146, checked1146⟩
  | ⟨13, _⟩ => ⟨row1147, checked1147⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Eighteen.Projection
