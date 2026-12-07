module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row546 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4494581/10000000), (2712699/2000000), (4202217/2500000)⟩],
    .empty⟩

theorem checked546 : row546.check Seed.band01.val.rho (Seed.band01.val.signs[7]'(by decide +kernel)) 0 := by decide +kernel

def row547 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2250503/5000000), (13509647/10000000), (16813483/10000000)⟩],
    .empty⟩

theorem checked547 : row547.check Seed.band01.val.rho (Seed.band01.val.signs[7]'(by decide +kernel)) 1 := by decide +kernel

def row548 : ProjectionRecord :=
  ⟨.defect,
    [⟨(280147/625000), (6670533/5000000), (8391211/5000000)⟩],
    .empty⟩

theorem checked548 : row548.check Seed.band01.val.rho (Seed.band01.val.signs[7]'(by decide +kernel)) 2 := by decide +kernel

def row549 : ProjectionRecord :=
  ⟨.defect,
    [⟨(560927/1250000), (2641631/2000000), (8390563/5000000)⟩],
    .empty⟩

theorem checked549 : row549.check Seed.band01.val.rho (Seed.band01.val.signs[7]'(by decide +kernel)) 3 := by decide +kernel

def row550 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4491783/10000000), (6537677/5000000), (8388431/5000000)⟩],
    .empty⟩

theorem checked550 : row550.check Seed.band01.val.rho (Seed.band01.val.signs[7]'(by decide +kernel)) 4 := by decide +kernel

def row551 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1123861/2500000), (12942679/10000000), (2096207/1250000)⟩],
    .empty⟩

theorem checked551 : row551.check Seed.band01.val.rho (Seed.band01.val.signs[7]'(by decide +kernel)) 5 := by decide +kernel

def row552 : ProjectionRecord :=
  ⟨.defect,
    [⟨(449839/1000000), (2562029/2000000), (16759537/10000000)⟩],
    .empty⟩

theorem checked552 : row552.check Seed.band01.val.rho (Seed.band01.val.signs[7]'(by decide +kernel)) 6 := by decide +kernel

def row553 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2250307/5000000), (12677769/10000000), (4186633/2500000)⟩],
    .empty⟩

theorem checked553 : row553.check Seed.band01.val.rho (Seed.band01.val.signs[7]'(by decide +kernel)) 7 := by decide +kernel

def row554 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4502109/10000000), (392049/312500), (16730669/10000000)⟩],
    .empty⟩

theorem checked554 : row554.check Seed.band01.val.rho (Seed.band01.val.signs[7]'(by decide +kernel)) 8 := by decide +kernel

def row555 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1121103/2500000), (12386483/10000000), (4171921/2500000)⟩],
    .empty⟩

theorem checked555 : row555.check Seed.band01.val.rho (Seed.band01.val.signs[7]'(by decide +kernel)) 9 := by decide +kernel

def row556 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4484431/10000000), (12255313/10000000), (2083281/1250000)⟩],
    .empty⟩

theorem checked556 : row556.check Seed.band01.val.rho (Seed.band01.val.signs[7]'(by decide +kernel)) 10 := by decide +kernel

def row557 : ProjectionRecord :=
  ⟨.defect,
    [⟨(896741/2000000), (3032361/2500000), (8321019/5000000)⟩],
    .empty⟩

theorem checked557 : row557.check Seed.band01.val.rho (Seed.band01.val.signs[7]'(by decide +kernel)) 11 := by decide +kernel

def row558 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4482231/10000000), (12003749/10000000), (8307541/5000000)⟩],
    .empty⟩

theorem checked558 : row558.check Seed.band01.val.rho (Seed.band01.val.signs[7]'(by decide +kernel)) 12 := by decide +kernel

def row559 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2224993/5000000), (2375649/2000000), (16464213/10000000)⟩],
    .empty⟩

theorem checked559 : row559.check Seed.band01.val.rho (Seed.band01.val.signs[7]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed039 : SignedCertificate Seed.band01.val.rho
    (Seed.band01.val.signs[7]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row546, checked546⟩
  | ⟨1, _⟩ => ⟨row547, checked547⟩
  | ⟨2, _⟩ => ⟨row548, checked548⟩
  | ⟨3, _⟩ => ⟨row549, checked549⟩
  | ⟨4, _⟩ => ⟨row550, checked550⟩
  | ⟨5, _⟩ => ⟨row551, checked551⟩
  | ⟨6, _⟩ => ⟨row552, checked552⟩
  | ⟨7, _⟩ => ⟨row553, checked553⟩
  | ⟨8, _⟩ => ⟨row554, checked554⟩
  | ⟨9, _⟩ => ⟨row555, checked555⟩
  | ⟨10, _⟩ => ⟨row556, checked556⟩
  | ⟨11, _⟩ => ⟨row557, checked557⟩
  | ⟨12, _⟩ => ⟨row558, checked558⟩
  | ⟨13, _⟩ => ⟨row559, checked559⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Seventeen.Projection
