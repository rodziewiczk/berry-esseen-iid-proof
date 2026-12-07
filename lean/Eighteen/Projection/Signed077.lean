module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1078 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3310147/10000000), (351761/250000), (2766103/2000000)⟩],
    .empty⟩

theorem checked1078 : row1078.check Seed.band02.val.rho (Seed.band02.val.signs[13]'(by decide +kernel)) 0 := by decide +kernel

def row1079 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3288439/10000000), (13938687/10000000), (13896511/10000000)⟩],
    .empty⟩

theorem checked1079 : row1079.check Seed.band02.val.rho (Seed.band02.val.signs[13]'(by decide +kernel)) 1 := by decide +kernel

def row1080 : ProjectionRecord :=
  ⟨.defect,
    [⟨(659449/2000000), (6855949/5000000), (697663/500000)⟩],
    .empty⟩

theorem checked1080 : row1080.check Seed.band02.val.rho (Seed.band02.val.signs[13]'(by decide +kernel)) 2 := by decide +kernel

def row1081 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3310551/10000000), (13484269/10000000), (1750103/1250000)⟩],
    .empty⟩

theorem checked1081 : row1081.check Seed.band02.val.rho (Seed.band02.val.signs[13]'(by decide +kernel)) 3 := by decide +kernel

def row1082 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3322317/10000000), (13255889/10000000), (14039279/10000000)⟩],
    .empty⟩

theorem checked1082 : row1082.check Seed.band02.val.rho (Seed.band02.val.signs[13]'(by decide +kernel)) 4 := by decide +kernel

def row1083 : ProjectionRecord :=
  ⟨.defect,
    [⟨(666491/2000000), (260537/200000), (7034353/5000000)⟩],
    .empty⟩

theorem checked1083 : row1083.check Seed.band02.val.rho (Seed.band02.val.signs[13]'(by decide +kernel)) 5 := by decide +kernel

def row1084 : ProjectionRecord :=
  ⟨.defect,
    [⟨(334089/1000000), (6398623/5000000), (14089199/10000000)⟩],
    .empty⟩

theorem checked1084 : row1084.check Seed.band02.val.rho (Seed.band02.val.signs[13]'(by decide +kernel)) 6 := by decide +kernel

def row1085 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1673777/5000000), (1256717/1000000), (1762607/1250000)⟩],
    .empty⟩

theorem checked1085 : row1085.check Seed.band02.val.rho (Seed.band02.val.signs[13]'(by decide +kernel)) 7 := by decide +kernel

def row1086 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1676193/5000000), (12336717/10000000), (14103783/10000000)⟩],
    .empty⟩

theorem checked1086 : row1086.check Seed.band02.val.rho (Seed.band02.val.signs[13]'(by decide +kernel)) 8 := by decide +kernel

def row1087 : ProjectionRecord :=
  ⟨.defect,
    [⟨(419417/1250000), (12105983/10000000), (3524523/2500000)⟩],
    .empty⟩

theorem checked1087 : row1087.check Seed.band02.val.rho (Seed.band02.val.signs[13]'(by decide +kernel)) 9 := by decide +kernel

def row1088 : ProjectionRecord :=
  ⟨.defect,
    [⟨(416549/1250000), (11839857/10000000), (3512117/2500000)⟩],
    .empty⟩

theorem checked1088 : row1088.check Seed.band02.val.rho (Seed.band02.val.signs[13]'(by decide +kernel)) 10 := by decide +kernel

def row1089 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3331461/10000000), (2905047/2500000), (14026041/10000000)⟩],
    .empty⟩

theorem checked1089 : row1089.check Seed.band02.val.rho (Seed.band02.val.signs[13]'(by decide +kernel)) 11 := by decide +kernel

def row1090 : ProjectionRecord :=
  ⟨.defect,
    [⟨(41877/125000), (11450307/10000000), (14048889/10000000)⟩],
    .empty⟩

theorem checked1090 : row1090.check Seed.band02.val.rho (Seed.band02.val.signs[13]'(by decide +kernel)) 12 := by decide +kernel

def row1091 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3352273/10000000), (5664229/5000000), (14023223/10000000)⟩],
    .empty⟩

theorem checked1091 : row1091.check Seed.band02.val.rho (Seed.band02.val.signs[13]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed077 : SignedCertificate Seed.band02.val.rho
    (Seed.band02.val.signs[13]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row1078, checked1078⟩
  | ⟨1, _⟩ => ⟨row1079, checked1079⟩
  | ⟨2, _⟩ => ⟨row1080, checked1080⟩
  | ⟨3, _⟩ => ⟨row1081, checked1081⟩
  | ⟨4, _⟩ => ⟨row1082, checked1082⟩
  | ⟨5, _⟩ => ⟨row1083, checked1083⟩
  | ⟨6, _⟩ => ⟨row1084, checked1084⟩
  | ⟨7, _⟩ => ⟨row1085, checked1085⟩
  | ⟨8, _⟩ => ⟨row1086, checked1086⟩
  | ⟨9, _⟩ => ⟨row1087, checked1087⟩
  | ⟨10, _⟩ => ⟨row1088, checked1088⟩
  | ⟨11, _⟩ => ⟨row1089, checked1089⟩
  | ⟨12, _⟩ => ⟨row1090, checked1090⟩
  | ⟨13, _⟩ => ⟨row1091, checked1091⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Eighteen.Projection
