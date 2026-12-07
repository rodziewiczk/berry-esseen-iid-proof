module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row4522 : ProjectionRecord :=
  ⟨.defect,
    [⟨(22456113/10000000), (5008747/2500000), (41995389/10000000)⟩],
    .empty⟩

theorem checked4522 : row4522.check Seed.band10.val.rho (Seed.band10.val.signs[3]'(by decide +kernel)) 0 := by decide +kernel

def row4523 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11163833/5000000), (2457699/1250000), (41481767/10000000)⟩],
    .empty⟩

theorem checked4523 : row4523.check Seed.band10.val.rho (Seed.band10.val.signs[3]'(by decide +kernel)) 1 := by decide +kernel

def row4524 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11072293/5000000), (19257493/10000000), (10233659/2500000)⟩],
    .empty⟩

theorem checked4524 : row4524.check Seed.band10.val.rho (Seed.band10.val.signs[3]'(by decide +kernel)) 2 := by decide +kernel

def row4525 : ProjectionRecord :=
  ⟨.defect,
    [⟨(21989103/10000000), (18884457/10000000), (40401613/10000000)⟩],
    .empty⟩

theorem checked4525 : row4525.check Seed.band10.val.rho (Seed.band10.val.signs[3]'(by decide +kernel)) 3 := by decide +kernel

def row4526 : ProjectionRecord :=
  ⟨.defect,
    [⟨(21781139/10000000), (18482809/10000000), (19918469/5000000)⟩],
    .empty⟩

theorem checked4526 : row4526.check Seed.band10.val.rho (Seed.band10.val.signs[3]'(by decide +kernel)) 4 := by decide +kernel

def row4527 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10798371/5000000), (3623463/2000000), (39284353/10000000)⟩],
    .empty⟩

theorem checked4527 : row4527.check Seed.band10.val.rho (Seed.band10.val.signs[3]'(by decide +kernel)) 5 := by decide +kernel

def row4528 : ProjectionRecord :=
  ⟨.defect,
    [⟨(21369449/10000000), (8867623/5000000), (38706051/10000000)⟩],
    .empty⟩

theorem checked4528 : row4528.check Seed.band10.val.rho (Seed.band10.val.signs[3]'(by decide +kernel)) 6 := by decide +kernel

def row4529 : ProjectionRecord :=
  ⟨.defect,
    [⟨(21128121/10000000), (6941/4000), (38118669/10000000)⟩],
    .empty⟩

theorem checked4529 : row4529.check Seed.band10.val.rho (Seed.band10.val.signs[3]'(by decide +kernel)) 7 := by decide +kernel

def row4530 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2613801/1250000), (4248833/2500000), (4692967/1250000)⟩],
    .empty⟩

theorem checked4530 : row4530.check Seed.band10.val.rho (Seed.band10.val.signs[3]'(by decide +kernel)) 8 := by decide +kernel

def row4531 : ProjectionRecord :=
  ⟨.defect,
    [⟨(20652127/10000000), (16618561/10000000), (18472417/5000000)⟩],
    .empty⟩

theorem checked4531 : row4531.check Seed.band10.val.rho (Seed.band10.val.signs[3]'(by decide +kernel)) 9 := by decide +kernel

def row4532 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2038199/1000000), (3248447/2000000), (36338373/10000000)⟩],
    .empty⟩

theorem checked4532 : row4532.check Seed.band10.val.rho (Seed.band10.val.signs[3]'(by decide +kernel)) 10 := by decide +kernel

def row4533 : ProjectionRecord :=
  ⟨.defect,
    [⟨(20103589/10000000), (158687/100000), (17863227/5000000)⟩],
    .empty⟩

theorem checked4533 : row4533.check Seed.band10.val.rho (Seed.band10.val.signs[3]'(by decide +kernel)) 11 := by decide +kernel

def row4534 : ProjectionRecord :=
  ⟨.defect,
    [⟨(19568273/10000000), (3874539/2500000), (34724033/10000000)⟩],
    .empty⟩

theorem checked4534 : row4534.check Seed.band10.val.rho (Seed.band10.val.signs[3]'(by decide +kernel)) 12 := by decide +kernel

def row4535 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2359053/1250000), (37827/25000), (8365501/2500000)⟩],
    .empty⟩

theorem checked4535 : row4535.check Seed.band10.val.rho (Seed.band10.val.signs[3]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed323 : SignedCertificate Seed.band10.val.rho
    (Seed.band10.val.signs[3]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row4522, checked4522⟩
  | ⟨1, _⟩ => ⟨row4523, checked4523⟩
  | ⟨2, _⟩ => ⟨row4524, checked4524⟩
  | ⟨3, _⟩ => ⟨row4525, checked4525⟩
  | ⟨4, _⟩ => ⟨row4526, checked4526⟩
  | ⟨5, _⟩ => ⟨row4527, checked4527⟩
  | ⟨6, _⟩ => ⟨row4528, checked4528⟩
  | ⟨7, _⟩ => ⟨row4529, checked4529⟩
  | ⟨8, _⟩ => ⟨row4530, checked4530⟩
  | ⟨9, _⟩ => ⟨row4531, checked4531⟩
  | ⟨10, _⟩ => ⟨row4532, checked4532⟩
  | ⟨11, _⟩ => ⟨row4533, checked4533⟩
  | ⟨12, _⟩ => ⟨row4534, checked4534⟩
  | ⟨13, _⟩ => ⟨row4535, checked4535⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step16.Projection
