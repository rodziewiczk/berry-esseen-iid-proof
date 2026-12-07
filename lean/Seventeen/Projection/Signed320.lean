module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row4480 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1174161/500000), (4398679/2500000), (45868907/10000000)⟩],
    .empty⟩

theorem checked4480 : row4480.check Seed.band10.val.rho (Seed.band10.val.signs[0]'(by decide +kernel)) 0 := by decide +kernel

def row4481 : ProjectionRecord :=
  ⟨.defect,
    [⟨(23383691/10000000), (17537009/10000000), (45601683/10000000)⟩],
    .empty⟩

theorem checked4481 : row4481.check Seed.band10.val.rho (Seed.band10.val.signs[0]'(by decide +kernel)) 1 := by decide +kernel

def row4482 : ProjectionRecord :=
  ⟨.defect,
    [⟨(23285087/10000000), (8714693/5000000), (1813409/400000)⟩],
    .empty⟩

theorem checked4482 : row4482.check Seed.band10.val.rho (Seed.band10.val.signs[0]'(by decide +kernel)) 2 := by decide +kernel

def row4483 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11607129/5000000), (17320161/10000000), (2817851/625000)⟩],
    .empty⟩

theorem checked4483 : row4483.check Seed.band10.val.rho (Seed.band10.val.signs[0]'(by decide +kernel)) 3 := by decide +kernel

def row4484 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11556371/5000000), (8594603/5000000), (4481783/1000000)⟩],
    .empty⟩

theorem checked4484 : row4484.check Seed.band10.val.rho (Seed.band10.val.signs[0]'(by decide +kernel)) 4 := by decide +kernel

def row4485 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4601571/2000000), (17056973/10000000), (22274119/5000000)⟩],
    .empty⟩

theorem checked4485 : row4485.check Seed.band10.val.rho (Seed.band10.val.signs[0]'(by decide +kernel)) 5 := by decide +kernel

def row4486 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11466213/5000000), (16947811/10000000), (276853/62500)⟩],
    .empty⟩

theorem checked4486 : row4486.check Seed.band10.val.rho (Seed.band10.val.signs[0]'(by decide +kernel)) 6 := by decide +kernel

def row4487 : ProjectionRecord :=
  ⟨.defect,
    [⟨(22826867/10000000), (3363493/2000000), (44026907/10000000)⟩],
    .empty⟩

theorem checked4487 : row4487.check Seed.band10.val.rho (Seed.band10.val.signs[0]'(by decide +kernel)) 7 := by decide +kernel

def row4488 : ProjectionRecord :=
  ⟨.defect,
    [⟨(22718223/10000000), (8343017/5000000), (437557/100000)⟩],
    .empty⟩

theorem checked4488 : row4488.check Seed.band10.val.rho (Seed.band10.val.signs[0]'(by decide +kernel)) 8 := by decide +kernel

def row4489 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4522053/2000000), (8278147/5000000), (21742557/5000000)⟩],
    .empty⟩

theorem checked4489 : row4489.check Seed.band10.val.rho (Seed.band10.val.signs[0]'(by decide +kernel)) 9 := by decide +kernel

def row4490 : ProjectionRecord :=
  ⟨.defect,
    [⟨(22529097/10000000), (16447407/10000000), (10807687/2500000)⟩],
    .empty⟩

theorem checked4490 : row4490.check Seed.band10.val.rho (Seed.band10.val.signs[0]'(by decide +kernel)) 10 := by decide +kernel

def row4491 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5573793/2500000), (16318097/10000000), (21381513/5000000)⟩],
    .empty⟩

theorem checked4491 : row4491.check Seed.band10.val.rho (Seed.band10.val.signs[0]'(by decide +kernel)) 11 := by decide +kernel

def row4492 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1101943/500000), (4046973/2500000), (42260981/10000000)⟩],
    .empty⟩

theorem checked4492 : row4492.check Seed.band10.val.rho (Seed.band10.val.signs[0]'(by decide +kernel)) 12 := by decide +kernel

def row4493 : ProjectionRecord :=
  ⟨.defect,
    [⟨(21781281/10000000), (16059273/10000000), (20877229/5000000)⟩],
    .empty⟩

theorem checked4493 : row4493.check Seed.band10.val.rho (Seed.band10.val.signs[0]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed320 : SignedCertificate Seed.band10.val.rho
    (Seed.band10.val.signs[0]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row4480, checked4480⟩
  | ⟨1, _⟩ => ⟨row4481, checked4481⟩
  | ⟨2, _⟩ => ⟨row4482, checked4482⟩
  | ⟨3, _⟩ => ⟨row4483, checked4483⟩
  | ⟨4, _⟩ => ⟨row4484, checked4484⟩
  | ⟨5, _⟩ => ⟨row4485, checked4485⟩
  | ⟨6, _⟩ => ⟨row4486, checked4486⟩
  | ⟨7, _⟩ => ⟨row4487, checked4487⟩
  | ⟨8, _⟩ => ⟨row4488, checked4488⟩
  | ⟨9, _⟩ => ⟨row4489, checked4489⟩
  | ⟨10, _⟩ => ⟨row4490, checked4490⟩
  | ⟨11, _⟩ => ⟨row4491, checked4491⟩
  | ⟨12, _⟩ => ⟨row4492, checked4492⟩
  | ⟨13, _⟩ => ⟨row4493, checked4493⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Seventeen.Projection
