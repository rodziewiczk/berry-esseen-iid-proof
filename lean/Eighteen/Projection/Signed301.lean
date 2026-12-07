module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row4214 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8431233/10000000), (19953211/10000000), (5675591/2500000)⟩],
    .empty⟩

theorem checked4214 : row4214.check Seed.band09.val.rho (Seed.band09.val.signs[13]'(by decide +kernel)) 0 := by decide +kernel

def row4215 : ProjectionRecord :=
  ⟨.defect,
    [⟨(268611/312500), (9737833/5000000), (5725857/2500000)⟩],
    .empty⟩

theorem checked4215 : row4215.check Seed.band09.val.rho (Seed.band09.val.signs[13]'(by decide +kernel)) 1 := by decide +kernel

def row4216 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8769403/10000000), (18943519/10000000), (4613447/2000000)⟩],
    .empty⟩

theorem checked4216 : row4216.check Seed.band09.val.rho (Seed.band09.val.signs[13]'(by decide +kernel)) 2 := by decide +kernel

def row4217 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4447929/5000000), (2297157/1250000), (11573769/5000000)⟩],
    .empty⟩

theorem checked4217 : row4217.check Seed.band09.val.rho (Seed.band09.val.signs[13]'(by decide +kernel)) 3 := by decide +kernel

def row4218 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9000901/10000000), (17804739/10000000), (926861/400000)⟩],
    .empty⟩

theorem checked4218 : row4218.check Seed.band09.val.rho (Seed.band09.val.signs[13]'(by decide +kernel)) 4 := by decide +kernel

def row4219 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9083399/10000000), (3445441/2000000), (23141759/10000000)⟩],
    .empty⟩

theorem checked4219 : row4219.check Seed.band09.val.rho (Seed.band09.val.signs[13]'(by decide +kernel)) 5 := by decide +kernel

def row4220 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4571279/5000000), (16645879/10000000), (11530393/5000000)⟩],
    .empty⟩

theorem checked4220 : row4220.check Seed.band09.val.rho (Seed.band09.val.signs[13]'(by decide +kernel)) 6 := by decide +kernel

def row4221 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5719/6250), (3207133/2000000), (11454381/5000000)⟩],
    .empty⟩

theorem checked4221 : row4221.check Seed.band09.val.rho (Seed.band09.val.signs[13]'(by decide +kernel)) 7 := by decide +kernel

def row4222 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2290431/2500000), (3863311/2500000), (1420817/625000)⟩],
    .empty⟩

theorem checked4222 : row4222.check Seed.band09.val.rho (Seed.band09.val.signs[13]'(by decide +kernel)) 8 := by decide +kernel

def row4223 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9119791/10000000), (14865533/10000000), (22490231/10000000)⟩],
    .empty⟩

theorem checked4223 : row4223.check Seed.band09.val.rho (Seed.band09.val.signs[13]'(by decide +kernel)) 9 := by decide +kernel

def row4224 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9142273/10000000), (900681/625000), (11199907/5000000)⟩],
    .empty⟩

theorem checked4224 : row4224.check Seed.band09.val.rho (Seed.band09.val.signs[13]'(by decide +kernel)) 10 := by decide +kernel

def row4225 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4594931/5000000), (1757027/1250000), (11248607/5000000)⟩],
    .empty⟩

theorem checked4225 : row4225.check Seed.band09.val.rho (Seed.band09.val.signs[13]'(by decide +kernel)) 11 := by decide +kernel

def row4226 : ProjectionRecord :=
  ⟨.defect,
    [⟨(918611/1000000), (853599/625000), (22523821/10000000)⟩],
    .empty⟩

theorem checked4226 : row4226.check Seed.band09.val.rho (Seed.band09.val.signs[13]'(by decide +kernel)) 12 := by decide +kernel

def row4227 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9047723/10000000), (2653681/2000000), (22228241/10000000)⟩],
    .empty⟩

theorem checked4227 : row4227.check Seed.band09.val.rho (Seed.band09.val.signs[13]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed301 : SignedCertificate Seed.band09.val.rho
    (Seed.band09.val.signs[13]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row4214, checked4214⟩
  | ⟨1, _⟩ => ⟨row4215, checked4215⟩
  | ⟨2, _⟩ => ⟨row4216, checked4216⟩
  | ⟨3, _⟩ => ⟨row4217, checked4217⟩
  | ⟨4, _⟩ => ⟨row4218, checked4218⟩
  | ⟨5, _⟩ => ⟨row4219, checked4219⟩
  | ⟨6, _⟩ => ⟨row4220, checked4220⟩
  | ⟨7, _⟩ => ⟨row4221, checked4221⟩
  | ⟨8, _⟩ => ⟨row4222, checked4222⟩
  | ⟨9, _⟩ => ⟨row4223, checked4223⟩
  | ⟨10, _⟩ => ⟨row4224, checked4224⟩
  | ⟨11, _⟩ => ⟨row4225, checked4225⟩
  | ⟨12, _⟩ => ⟨row4226, checked4226⟩
  | ⟨13, _⟩ => ⟨row4227, checked4227⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Eighteen.Projection
