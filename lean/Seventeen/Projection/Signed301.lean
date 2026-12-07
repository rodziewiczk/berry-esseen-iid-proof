module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row4214 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4542749/5000000), (4019513/2000000), (5709751/2500000)⟩],
    .empty⟩

theorem checked4214 : row4214.check Seed.band09.val.rho (Seed.band09.val.signs[13]'(by decide +kernel)) 0 := by decide +kernel

def row4215 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9259763/10000000), (980957/500000), (23037257/10000000)⟩],
    .empty⟩

theorem checked4215 : row4215.check Seed.band09.val.rho (Seed.band09.val.signs[13]'(by decide +kernel)) 1 := by decide +kernel

def row4216 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9446083/10000000), (3817573/2000000), (11599933/5000000)⟩],
    .empty⟩

theorem checked4216 : row4216.check Seed.band09.val.rho (Seed.band09.val.signs[13]'(by decide +kernel)) 2 := by decide +kernel

def row4217 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9580251/10000000), (289391/156250), (5819437/2500000)⟩],
    .empty⟩

theorem checked4217 : row4217.check Seed.band09.val.rho (Seed.band09.val.signs[13]'(by decide +kernel)) 3 := by decide +kernel

def row4218 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9691727/10000000), (4486993/2500000), (11649753/5000000)⟩],
    .empty⟩

theorem checked4218 : row4218.check Seed.band09.val.rho (Seed.band09.val.signs[13]'(by decide +kernel)) 4 := by decide +kernel

def row4219 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4889649/5000000), (3473987/2000000), (1454231/625000)⟩],
    .empty⟩

theorem checked4219 : row4219.check Seed.band09.val.rho (Seed.band09.val.signs[13]'(by decide +kernel)) 5 := by decide +kernel

def row4220 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9842119/10000000), (1678813/1000000), (23184853/10000000)⟩],
    .empty⟩

theorem checked4220 : row4220.check Seed.band09.val.rho (Seed.band09.val.signs[13]'(by decide +kernel)) 6 := by decide +kernel

def row4221 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4924299/5000000), (1617599/1000000), (2878727/1250000)⟩],
    .empty⟩

theorem checked4221 : row4221.check Seed.band09.val.rho (Seed.band09.val.signs[13]'(by decide +kernel)) 7 := by decide +kernel

def row4222 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4930333/5000000), (974393/625000), (1428287/625000)⟩],
    .empty⟩

theorem checked4222 : row4222.check Seed.band09.val.rho (Seed.band09.val.signs[13]'(by decide +kernel)) 8 := by decide +kernel

def row4223 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1962763/2000000), (937391/625000), (11303353/5000000)⟩],
    .empty⟩

theorem checked4223 : row4223.check Seed.band09.val.rho (Seed.band09.val.signs[13]'(by decide +kernel)) 9 := by decide +kernel

def row4224 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4918037/5000000), (7270983/5000000), (11257033/5000000)⟩],
    .empty⟩

theorem checked4224 : row4224.check Seed.band09.val.rho (Seed.band09.val.signs[13]'(by decide +kernel)) 10 := by decide +kernel

def row4225 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9884873/10000000), (14186329/10000000), (5652461/2500000)⟩],
    .empty⟩

theorem checked4225 : row4225.check Seed.band09.val.rho (Seed.band09.val.signs[13]'(by decide +kernel)) 11 := by decide +kernel

def row4226 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(9876911/10000000), (6892443/5000000), (22633361/10000000)⟩],
    .empty⟩

theorem checked4226 : row4226.check Seed.band09.val.rho (Seed.band09.val.signs[13]'(by decide +kernel)) 12 := by decide +kernel

def row4227 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(9728039/10000000), (3348553/2500000), (22336837/10000000)⟩],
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

end Sharp.Seventeen.Projection
