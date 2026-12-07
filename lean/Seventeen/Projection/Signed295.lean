module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row4130 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3000089/2000000), (20562461/10000000), (6654537/2000000)⟩],
    .empty⟩

theorem checked4130 : row4130.check Seed.band09.val.rho (Seed.band09.val.signs[7]'(by decide +kernel)) 0 := by decide +kernel

def row4131 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1500117/1000000), (10017429/5000000), (16476643/5000000)⟩],
    .empty⟩

theorem checked4131 : row4131.check Seed.band09.val.rho (Seed.band09.val.signs[7]'(by decide +kernel)) 1 := by decide +kernel

def row4132 : ProjectionRecord :=
  ⟨.defect,
    [⟨(14978289/10000000), (19505773/10000000), (16300237/5000000)⟩],
    .empty⟩

theorem checked4132 : row4132.check Seed.band09.val.rho (Seed.band09.val.signs[7]'(by decide +kernel)) 2 := by decide +kernel

def row4133 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7464513/5000000), (18973231/10000000), (32213987/10000000)⟩],
    .empty⟩

theorem checked4133 : row4133.check Seed.band09.val.rho (Seed.band09.val.signs[7]'(by decide +kernel)) 3 := by decide +kernel

def row4134 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7413223/5000000), (4603663/2500000), (15888451/5000000)⟩],
    .empty⟩

theorem checked4134 : row4134.check Seed.band09.val.rho (Seed.band09.val.signs[7]'(by decide +kernel)) 4 := by decide +kernel

def row4135 : ProjectionRecord :=
  ⟨.defect,
    [⟨(14735547/10000000), (8942779/5000000), (1566757/500000)⟩],
    .empty⟩

theorem checked4135 : row4135.check Seed.band09.val.rho (Seed.band09.val.signs[7]'(by decide +kernel)) 5 := by decide +kernel

def row4136 : ProjectionRecord :=
  ⟨.defect,
    [⟨(182381/125000), (8665063/5000000), (15422417/5000000)⟩],
    .empty⟩

theorem checked4136 : row4136.check Seed.band09.val.rho (Seed.band09.val.signs[7]'(by decide +kernel)) 6 := by decide +kernel

def row4137 : ProjectionRecord :=
  ⟨.defect,
    [⟨(722877/500000), (3362119/2000000), (30352031/10000000)⟩],
    .empty⟩

theorem checked4137 : row4137.check Seed.band09.val.rho (Seed.band09.val.signs[7]'(by decide +kernel)) 7 := by decide +kernel

def row4138 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3568261/2500000), (406989/250000), (29814491/10000000)⟩],
    .empty⟩

theorem checked4138 : row4138.check Seed.band09.val.rho (Seed.band09.val.signs[7]'(by decide +kernel)) 8 := by decide +kernel

def row4139 : ProjectionRecord :=
  ⟨.defect,
    [⟨(14070541/10000000), (7875923/5000000), (29255669/10000000)⟩],
    .empty⟩

theorem checked4139 : row4139.check Seed.band09.val.rho (Seed.band09.val.signs[7]'(by decide +kernel)) 9 := by decide +kernel

def row4140 : ProjectionRecord :=
  ⟨.defect,
    [⟨(13851017/10000000), (3807017/2500000), (573537/200000)⟩],
    .empty⟩

theorem checked4140 : row4140.check Seed.band09.val.rho (Seed.band09.val.signs[7]'(by decide +kernel)) 10 := by decide +kernel

def row4141 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2723443/2000000), (7355101/5000000), (28080413/10000000)⟩],
    .empty⟩

theorem checked4141 : row4141.check Seed.band09.val.rho (Seed.band09.val.signs[7]'(by decide +kernel)) 11 := by decide +kernel

def row4142 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6668669/5000000), (7098007/5000000), (27410897/10000000)⟩],
    .empty⟩

theorem checked4142 : row4142.check Seed.band09.val.rho (Seed.band09.val.signs[7]'(by decide +kernel)) 12 := by decide +kernel

def row4143 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12688349/10000000), (2733237/2000000), (26081539/10000000)⟩],
    .empty⟩

theorem checked4143 : row4143.check Seed.band09.val.rho (Seed.band09.val.signs[7]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed295 : SignedCertificate Seed.band09.val.rho
    (Seed.band09.val.signs[7]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row4130, checked4130⟩
  | ⟨1, _⟩ => ⟨row4131, checked4131⟩
  | ⟨2, _⟩ => ⟨row4132, checked4132⟩
  | ⟨3, _⟩ => ⟨row4133, checked4133⟩
  | ⟨4, _⟩ => ⟨row4134, checked4134⟩
  | ⟨5, _⟩ => ⟨row4135, checked4135⟩
  | ⟨6, _⟩ => ⟨row4136, checked4136⟩
  | ⟨7, _⟩ => ⟨row4137, checked4137⟩
  | ⟨8, _⟩ => ⟨row4138, checked4138⟩
  | ⟨9, _⟩ => ⟨row4139, checked4139⟩
  | ⟨10, _⟩ => ⟨row4140, checked4140⟩
  | ⟨11, _⟩ => ⟨row4141, checked4141⟩
  | ⟨12, _⟩ => ⟨row4142, checked4142⟩
  | ⟨13, _⟩ => ⟨row4143, checked4143⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Seventeen.Projection
