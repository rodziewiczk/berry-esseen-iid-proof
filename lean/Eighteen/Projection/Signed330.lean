module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row4620 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1540319/1250000), (5319709/2500000), (7342593/2500000)⟩],
    .empty⟩

theorem checked4620 : row4620.check Seed.band10.val.rho (Seed.band10.val.signs[10]'(by decide +kernel)) 0 := by decide +kernel

def row4621 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12461403/10000000), (5171613/2500000), (29300409/10000000)⟩],
    .empty⟩

theorem checked4621 : row4621.check Seed.band10.val.rho (Seed.band10.val.signs[10]'(by decide +kernel)) 1 := by decide +kernel

def row4622 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12538107/10000000), (2005857/1000000), (582957/200000)⟩],
    .empty⟩

theorem checked4622 : row4622.check Seed.band10.val.rho (Seed.band10.val.signs[10]'(by decide +kernel)) 2 := by decide +kernel

def row4623 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12617661/10000000), (19454851/10000000), (28965657/10000000)⟩],
    .empty⟩

theorem checked4623 : row4623.check Seed.band10.val.rho (Seed.band10.val.signs[10]'(by decide +kernel)) 3 := by decide +kernel

def row4624 : ProjectionRecord :=
  ⟨.defect,
    [⟨(631887/500000), (4705403/2500000), (28710759/10000000)⟩],
    .empty⟩

theorem checked4624 : row4624.check Seed.band10.val.rho (Seed.band10.val.signs[10]'(by decide +kernel)) 4 := by decide +kernel

def row4625 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2525573/2000000), (18186233/10000000), (28408257/10000000)⟩],
    .empty⟩

theorem checked4625 : row4625.check Seed.band10.val.rho (Seed.band10.val.signs[10]'(by decide +kernel)) 5 := by decide +kernel

def row4626 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12585359/10000000), (17547323/10000000), (5611773/2000000)⟩],
    .empty⟩

theorem checked4626 : row4626.check Seed.band10.val.rho (Seed.band10.val.signs[10]'(by decide +kernel)) 6 := by decide +kernel

def row4627 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1564593/1250000), (676453/400000), (27669581/10000000)⟩],
    .empty⟩

theorem checked4627 : row4627.check Seed.band10.val.rho (Seed.band10.val.signs[10]'(by decide +kernel)) 7 := by decide +kernel

def row4628 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6194487/5000000), (8133761/5000000), (3402383/1250000)⟩],
    .empty⟩

theorem checked4628 : row4628.check Seed.band10.val.rho (Seed.band10.val.signs[10]'(by decide +kernel)) 8 := by decide +kernel

def row4629 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1223479/1000000), (15630937/10000000), (13366189/5000000)⟩],
    .empty⟩

theorem checked4629 : row4629.check Seed.band10.val.rho (Seed.band10.val.signs[10]'(by decide +kernel)) 9 := by decide +kernel

def row4630 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3021191/2500000), (3755727/2500000), (6558103/2500000)⟩],
    .empty⟩

theorem checked4630 : row4630.check Seed.band10.val.rho (Seed.band10.val.signs[10]'(by decide +kernel)) 10 := by decide +kernel

def row4631 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11853799/10000000), (3592987/2500000), (25660667/10000000)⟩],
    .empty⟩

theorem checked4631 : row4631.check Seed.band10.val.rho (Seed.band10.val.signs[10]'(by decide +kernel)) 11 := by decide +kernel

def row4632 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11627599/10000000), (13750323/10000000), (3134791/1250000)⟩],
    .empty⟩

theorem checked4632 : row4632.check Seed.band10.val.rho (Seed.band10.val.signs[10]'(by decide +kernel)) 12 := by decide +kernel

def row4633 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11150577/10000000), (13180951/10000000), (23985697/10000000)⟩],
    .empty⟩

theorem checked4633 : row4633.check Seed.band10.val.rho (Seed.band10.val.signs[10]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed330 : SignedCertificate Seed.band10.val.rho
    (Seed.band10.val.signs[10]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row4620, checked4620⟩
  | ⟨1, _⟩ => ⟨row4621, checked4621⟩
  | ⟨2, _⟩ => ⟨row4622, checked4622⟩
  | ⟨3, _⟩ => ⟨row4623, checked4623⟩
  | ⟨4, _⟩ => ⟨row4624, checked4624⟩
  | ⟨5, _⟩ => ⟨row4625, checked4625⟩
  | ⟨6, _⟩ => ⟨row4626, checked4626⟩
  | ⟨7, _⟩ => ⟨row4627, checked4627⟩
  | ⟨8, _⟩ => ⟨row4628, checked4628⟩
  | ⟨9, _⟩ => ⟨row4629, checked4629⟩
  | ⟨10, _⟩ => ⟨row4630, checked4630⟩
  | ⟨11, _⟩ => ⟨row4631, checked4631⟩
  | ⟨12, _⟩ => ⟨row4632, checked4632⟩
  | ⟨13, _⟩ => ⟨row4633, checked4633⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Eighteen.Projection
