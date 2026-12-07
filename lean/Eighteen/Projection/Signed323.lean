module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row4522 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1958107/1000000), (19733081/10000000), (10439653/2500000)⟩],
    .empty⟩

theorem checked4522 : row4522.check Seed.band10.val.rho (Seed.band10.val.signs[3]'(by decide +kernel)) 0 := by decide +kernel

def row4523 : ProjectionRecord :=
  ⟨.defect,
    [⟨(19469483/10000000), (19365143/10000000), (41248643/10000000)⟩],
    .empty⟩

theorem checked4523 : row4523.check Seed.band10.val.rho (Seed.band10.val.signs[3]'(by decide +kernel)) 1 := by decide +kernel

def row4524 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3862951/2000000), (18970563/10000000), (318034/78125)⟩],
    .empty⟩

theorem checked4524 : row4524.check Seed.band10.val.rho (Seed.band10.val.signs[3]'(by decide +kernel)) 2 := by decide +kernel

def row4525 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4794793/2500000), (46507/25000), (40178717/10000000)⟩],
    .empty⟩

theorem checked4525 : row4525.check Seed.band10.val.rho (Seed.band10.val.signs[3]'(by decide +kernel)) 3 := by decide +kernel

def row4526 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9501091/5000000), (3643087/2000000), (19810251/5000000)⟩],
    .empty⟩

theorem checked4526 : row4526.check Seed.band10.val.rho (Seed.band10.val.signs[3]'(by decide +kernel)) 4 := by decide +kernel

def row4527 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3768417/2000000), (893013/500000), (9767947/2500000)⟩],
    .empty⟩

theorem checked4527 : row4527.check Seed.band10.val.rho (Seed.band10.val.signs[3]'(by decide +kernel)) 5 := by decide +kernel

def row4528 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4661667/2500000), (2185727/1250000), (2406181/625000)⟩],
    .empty⟩

theorem checked4528 : row4528.check Seed.band10.val.rho (Seed.band10.val.signs[3]'(by decide +kernel)) 6 := by decide +kernel

def row4529 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9219891/5000000), (1069461/625000), (37917437/10000000)⟩],
    .empty⟩

theorem checked4529 : row4529.check Seed.band10.val.rho (Seed.band10.val.signs[3]'(by decide +kernel)) 7 := by decide +kernel

def row4530 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4562509/2500000), (4189911/2500000), (18672993/5000000)⟩],
    .empty⟩

theorem checked4530 : row4530.check Seed.band10.val.rho (Seed.band10.val.signs[3]'(by decide +kernel)) 8 := by decide +kernel

def row4531 : ProjectionRecord :=
  ⟨.defect,
    [⟨(18027001/10000000), (3278031/2000000), (18376049/5000000)⟩],
    .empty⟩

theorem checked4531 : row4531.check Seed.band10.val.rho (Seed.band10.val.signs[3]'(by decide +kernel)) 9 := by decide +kernel

def row4532 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1779431/1000000), (16021697/10000000), (36151107/10000000)⟩],
    .empty⟩

theorem checked4532 : row4532.check Seed.band10.val.rho (Seed.band10.val.signs[3]'(by decide +kernel)) 10 := by decide +kernel

def row4533 : ProjectionRecord :=
  ⟨.defect,
    [⟨(17554173/10000000), (782793/500000), (2221531/625000)⟩],
    .empty⟩

theorem checked4533 : row4533.check Seed.band10.val.rho (Seed.band10.val.signs[3]'(by decide +kernel)) 11 := by decide +kernel

def row4534 : ProjectionRecord :=
  ⟨.defect,
    [⟨(17086121/10000000), (15292849/10000000), (17273089/5000000)⟩],
    .empty⟩

theorem checked4534 : row4534.check Seed.band10.val.rho (Seed.band10.val.signs[3]'(by decide +kernel)) 12 := by decide +kernel

def row4535 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3295139/2000000), (7466433/5000000), (2080467/625000)⟩],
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

end Sharp.Eighteen.Projection
