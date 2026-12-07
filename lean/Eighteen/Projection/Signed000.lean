module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row0 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4260819/10000000), (1533027/1250000), (690093/400000)⟩],
    .empty⟩

theorem checked0 : row0.check Seed.band00.val.rho (Seed.band00.val.signs[0]'(by decide +kernel)) 0 := by decide +kernel

def row1 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4261219/10000000), (153249/125000), (8624739/5000000)⟩],
    .empty⟩

theorem checked1 : row1.check Seed.band00.val.rho (Seed.band00.val.signs[0]'(by decide +kernel)) 1 := by decide +kernel

def row2 : ProjectionRecord :=
  ⟨.defect,
    [⟨(424309/1000000), (2445083/2000000), (1721953/1000000)⟩],
    .empty⟩

theorem checked2 : row2.check Seed.band00.val.rho (Seed.band00.val.signs[0]'(by decide +kernel)) 2 := by decide +kernel

def row3 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1060859/2500000), (12220883/10000000), (17216457/10000000)⟩],
    .empty⟩

theorem checked3 : row3.check Seed.band00.val.rho (Seed.band00.val.signs[0]'(by decide +kernel)) 3 := by decide +kernel

def row4 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2121877/5000000), (12216231/10000000), (17213263/10000000)⟩],
    .empty⟩

theorem checked4 : row4.check Seed.band00.val.rho (Seed.band00.val.signs[0]'(by decide +kernel)) 4 := by decide +kernel

def row5 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4242213/10000000), (610573/500000), (17201357/10000000)⟩],
    .empty⟩

theorem checked5 : row5.check Seed.band00.val.rho (Seed.band00.val.signs[0]'(by decide +kernel)) 5 := by decide +kernel

def row6 : ProjectionRecord :=
  ⟨.defect,
    [⟨(211849/500000), (1220657/1000000), (8586069/5000000)⟩],
    .empty⟩

theorem checked6 : row6.check Seed.band00.val.rho (Seed.band00.val.signs[0]'(by decide +kernel)) 6 := by decide +kernel

def row7 : ProjectionRecord :=
  ⟨.defect,
    [⟨(846343/2000000), (3050391/2500000), (17142777/10000000)⟩],
    .empty⟩

theorem checked7 : row7.check Seed.band00.val.rho (Seed.band00.val.signs[0]'(by decide +kernel)) 7 := by decide +kernel

def row8 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4226419/10000000), (6096287/5000000), (684531/400000)⟩],
    .empty⟩

theorem checked8 : row8.check Seed.band00.val.rho (Seed.band00.val.signs[0]'(by decide +kernel)) 8 := by decide +kernel

def row9 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1055273/2500000), (12167369/10000000), (8541817/5000000)⟩],
    .empty⟩

theorem checked9 : row9.check Seed.band00.val.rho (Seed.band00.val.signs[0]'(by decide +kernel)) 9 := by decide +kernel

def row10 : ProjectionRecord :=
  ⟨.defect,
    [⟨(843147/2000000), (3035747/2500000), (3410771/2000000)⟩],
    .empty⟩

theorem checked10 : row10.check Seed.band00.val.rho (Seed.band00.val.signs[0]'(by decide +kernel)) 10 := by decide +kernel

def row11 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4210349/10000000), (2423723/2000000), (17023941/10000000)⟩],
    .empty⟩

theorem checked11 : row11.check Seed.band00.val.rho (Seed.band00.val.signs[0]'(by decide +kernel)) 11 := by decide +kernel

def row12 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4204933/10000000), (3023563/2500000), (8496947/5000000)⟩],
    .empty⟩

theorem checked12 : row12.check Seed.band00.val.rho (Seed.band00.val.signs[0]'(by decide +kernel)) 12 := by decide +kernel

def row13 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4199489/10000000), (12069897/10000000), (8481857/5000000)⟩],
    .empty⟩

theorem checked13 : row13.check Seed.band00.val.rho (Seed.band00.val.signs[0]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed000 : SignedCertificate Seed.band00.val.rho
    (Seed.band00.val.signs[0]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row0, checked0⟩
  | ⟨1, _⟩ => ⟨row1, checked1⟩
  | ⟨2, _⟩ => ⟨row2, checked2⟩
  | ⟨3, _⟩ => ⟨row3, checked3⟩
  | ⟨4, _⟩ => ⟨row4, checked4⟩
  | ⟨5, _⟩ => ⟨row5, checked5⟩
  | ⟨6, _⟩ => ⟨row6, checked6⟩
  | ⟨7, _⟩ => ⟨row7, checked7⟩
  | ⟨8, _⟩ => ⟨row8, checked8⟩
  | ⟨9, _⟩ => ⟨row9, checked9⟩
  | ⟨10, _⟩ => ⟨row10, checked10⟩
  | ⟨11, _⟩ => ⟨row11, checked11⟩
  | ⟨12, _⟩ => ⟨row12, checked12⟩
  | ⟨13, _⟩ => ⟨row13, checked13⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Eighteen.Projection
