module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1134 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2187/6250), (7212061/5000000), (2847131/2500000)⟩],
    .empty⟩

theorem checked1134 : row1134.check Seed.band02.val.rho (Seed.band02.val.signs[17]'(by decide +kernel)) 0 := by decide +kernel

def row1135 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1739793/5000000), (2863059/2000000), (179413/156250)⟩],
    .empty⟩

theorem checked1135 : row1135.check Seed.band02.val.rho (Seed.band02.val.signs[17]'(by decide +kernel)) 1 := by decide +kernel

def row1136 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1729817/5000000), (2826279/2000000), (11608927/10000000)⟩],
    .empty⟩

theorem checked1136 : row1136.check Seed.band02.val.rho (Seed.band02.val.signs[17]'(by decide +kernel)) 2 := by decide +kernel

def row1137 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3412149/10000000), (13907841/10000000), (730461/625000)⟩],
    .empty⟩

theorem checked1137 : row1137.check Seed.band02.val.rho (Seed.band02.val.signs[17]'(by decide +kernel)) 3 := by decide +kernel

def row1138 : ProjectionRecord :=
  ⟨.defect,
    [⟨(84341/250000), (13699781/10000000), (11772977/10000000)⟩],
    .empty⟩

theorem checked1138 : row1138.check Seed.band02.val.rho (Seed.band02.val.signs[17]'(by decide +kernel)) 4 := by decide +kernel

def row1139 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3358623/10000000), (3395641/2500000), (477469/400000)⟩],
    .empty⟩

theorem checked1139 : row1139.check Seed.band02.val.rho (Seed.band02.val.signs[17]'(by decide +kernel)) 5 := by decide +kernel

def row1140 : ProjectionRecord :=
  ⟨.defect,
    [⟨(334401/1000000), (105293/78125), (12107779/10000000)⟩],
    .empty⟩

theorem checked1140 : row1140.check Seed.band02.val.rho (Seed.band02.val.signs[17]'(by decide +kernel)) 6 := by decide +kernel

def row1141 : ProjectionRecord :=
  ⟨.defect,
    [⟨(52011/156250), (66841/50000), (12271759/10000000)⟩,
     ⟨(19831/100000), (6876981/10000000), (7190943/10000000)⟩],
    .empty⟩

theorem checked1141 : row1141.check Seed.band02.val.rho (Seed.band02.val.signs[17]'(by decide +kernel)) 7 := by decide +kernel

def row1142 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1656387/5000000), (6627371/5000000), (2485703/2000000)⟩,
     ⟨(15703/78125), (169579/250000), (7284781/10000000)⟩],
    .empty⟩

theorem checked1142 : row1142.check Seed.band02.val.rho (Seed.band02.val.signs[17]'(by decide +kernel)) 8 := by decide +kernel

def row1143 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3296291/10000000), (13137221/10000000), (6288957/5000000)⟩,
     ⟨(507663/2500000), (267541/400000), (7332207/10000000)⟩],
    .empty⟩

theorem checked1143 : row1143.check Seed.band02.val.rho (Seed.band02.val.signs[17]'(by decide +kernel)) 9 := by decide +kernel

def row1144 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3279327/10000000), (6507867/5000000), (6359917/5000000)⟩,
     ⟨(2047757/10000000), (1648297/2500000), (147097/200000)⟩],
    .empty⟩

theorem checked1144 : row1144.check Seed.band02.val.rho (Seed.band02.val.signs[17]'(by decide +kernel)) 10 := by decide +kernel

def row1145 : ProjectionRecord :=
  ⟨.defect,
    [⟨(81549/250000), (2578077/2000000), (6427081/5000000)⟩,
     ⟨(2064119/10000000), (6497261/10000000), (7372969/10000000)⟩],
    .empty⟩

theorem checked1145 : row1145.check Seed.band02.val.rho (Seed.band02.val.signs[17]'(by decide +kernel)) 11 := by decide +kernel

def row1146 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3292187/10000000), (12761277/10000000), (6490401/5000000)⟩,
     ⟨(260121/1250000), (640721/1000000), (3698721/5000000)⟩],
    .empty⟩

theorem checked1146 : row1146.check Seed.band02.val.rho (Seed.band02.val.signs[17]'(by decide +kernel)) 12 := by decide +kernel

def row1147 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1653667/5000000), (12628523/10000000), (520419/400000)⟩,
     ⟨(2086293/10000000), (6314819/10000000), (7346443/10000000)⟩],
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

end Sharp.Seventeen.Projection
