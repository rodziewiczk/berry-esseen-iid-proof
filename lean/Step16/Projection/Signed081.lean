module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1134 : ProjectionRecord :=
  ⟨.defect,
    [⟨(760883/2000000), (14541301/10000000), (5755447/5000000)⟩],
    .empty⟩

theorem checked1134 : row1134.check Seed.band02.val.rho (Seed.band02.val.signs[17]'(by decide +kernel)) 0 := by decide +kernel

def row1135 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1891761/5000000), (7216109/5000000), (2901/2500)⟩],
    .empty⟩

theorem checked1135 : row1135.check Seed.band02.val.rho (Seed.band02.val.signs[17]'(by decide +kernel)) 1 := by decide +kernel

def row1136 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3764459/10000000), (2850199/2000000), (1466683/1250000)⟩],
    .empty⟩

theorem checked1136 : row1136.check Seed.band02.val.rho (Seed.band02.val.signs[17]'(by decide +kernel)) 2 := by decide +kernel

def row1137 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3713883/10000000), (7013817/5000000), (11814619/10000000)⟩],
    .empty⟩

theorem checked1137 : row1137.check Seed.band02.val.rho (Seed.band02.val.signs[17]'(by decide +kernel)) 3 := by decide +kernel

def row1138 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3672897/10000000), (3454923/2500000), (11900097/10000000)⟩],
    .empty⟩

theorem checked1138 : row1138.check Seed.band02.val.rho (Seed.band02.val.signs[17]'(by decide +kernel)) 4 := by decide +kernel

def row1139 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3656987/10000000), (2740549/2000000), (3015761/2500000)⟩,
     ⟨(525953/2500000), (7144697/10000000), (221247/312500)⟩],
    .empty⟩

theorem checked1139 : row1139.check Seed.band02.val.rho (Seed.band02.val.signs[17]'(by decide +kernel)) 5 := by decide +kernel

def row1140 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3641499/10000000), (6799021/5000000), (12233409/10000000)⟩,
     ⟨(1060567/5000000), (1410469/2000000), (7196853/10000000)⟩],
    .empty⟩

theorem checked1140 : row1140.check Seed.band02.val.rho (Seed.band02.val.signs[17]'(by decide +kernel)) 6 := by decide +kernel

def row1141 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3625271/10000000), (843069/625000), (12396723/10000000)⟩,
     ⟨(430031/2000000), (3479461/5000000), (3647057/5000000)⟩],
    .empty⟩

theorem checked1141 : row1141.check Seed.band02.val.rho (Seed.band02.val.signs[17]'(by decide +kernel)) 7 := by decide +kernel

def row1142 : ProjectionRecord :=
  ⟨.defect,
    [⟨(451047/1250000), (836001/625000), (6276419/5000000)⟩,
     ⟨(2179259/10000000), (3432271/5000000), (1477647/2000000)⟩],
    .empty⟩

theorem checked1142 : row1142.check Seed.band02.val.rho (Seed.band02.val.signs[17]'(by decide +kernel)) 8 := by decide +kernel

def row1143 : ProjectionRecord :=
  ⟨.defect,
    [⟨(359089/1000000), (1657359/1250000), (635081/500000)⟩,
     ⟨(2201657/10000000), (3384659/5000000), (1487221/2000000)⟩],
    .empty⟩

theorem checked1143 : row1143.check Seed.band02.val.rho (Seed.band02.val.signs[17]'(by decide +kernel)) 9 := by decide +kernel

def row1144 : ProjectionRecord :=
  ⟨.defect,
    [⟨(357289/1000000), (13137767/10000000), (3210737/2500000)⟩,
     ⟨(555053/2500000), (1668341/2500000), (7459269/10000000)⟩],
    .empty⟩

theorem checked1144 : row1144.check Seed.band02.val.rho (Seed.band02.val.signs[17]'(by decide +kernel)) 10 := by decide +kernel

def row1145 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3554457/10000000), (6506401/5000000), (1622089/1250000)⟩,
     ⟨(55949/250000), (822099/1250000), (7477893/10000000)⟩],
    .empty⟩

theorem checked1145 : row1145.check Seed.band02.val.rho (Seed.band02.val.signs[17]'(by decide +kernel)) 11 := by decide +kernel

def row1146 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3586853/10000000), (12884081/10000000), (3275703/2500000)⟩,
     ⟨(2256373/10000000), (6486531/10000000), (1500769/2000000)⟩],
    .empty⟩

theorem checked1146 : row1146.check Seed.band02.val.rho (Seed.band02.val.signs[17]'(by decide +kernel)) 12 := by decide +kernel

def row1147 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(1801517/5000000), (6375857/5000000), (13132297/10000000)⟩,
     ⟨(2258461/10000000), (3196879/5000000), (3715057/5000000)⟩],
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

end Sharp.Step16.Projection
