module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row4522 : ProjectionRecord :=
  ⟨.defect,
    [⟨(20917003/10000000), (9935813/5000000), (2616697/625000)⟩],
    .empty⟩

theorem checked4522 : row4522.check Seed.band10.val.rho (Seed.band10.val.signs[3]'(by decide +kernel)) 0 := by decide +kernel

def row4523 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5199399/2500000), (4875289/2500000), (20677747/5000000)⟩],
    .empty⟩

theorem checked4523 : row4523.check Seed.band10.val.rho (Seed.band10.val.signs[3]'(by decide +kernel)) 1 := by decide +kernel

def row4524 : ProjectionRecord :=
  ⟨.defect,
    [⟨(20629871/10000000), (19102161/10000000), (1020301/250000)⟩],
    .empty⟩

theorem checked4524 : row4524.check Seed.band10.val.rho (Seed.band10.val.signs[3]'(by decide +kernel)) 2 := by decide +kernel

def row4525 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10242519/5000000), (1170747/625000), (40280837/10000000)⟩],
    .empty⟩

theorem checked4525 : row4525.check Seed.band10.val.rho (Seed.band10.val.signs[3]'(by decide +kernel)) 3 := by decide +kernel

def row4526 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5073453/2500000), (9167941/5000000), (7943927/2000000)⟩],
    .empty⟩

theorem checked4526 : row4526.check Seed.band10.val.rho (Seed.band10.val.signs[3]'(by decide +kernel)) 4 := by decide +kernel

def row4527 : ProjectionRecord :=
  ⟨.defect,
    [⟨(20122459/10000000), (4494513/2500000), (39169139/10000000)⟩],
    .empty⟩

theorem checked4527 : row4527.check Seed.band10.val.rho (Seed.band10.val.signs[3]'(by decide +kernel)) 5 := by decide +kernel

def row4528 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9956157/5000000), (3520013/2000000), (38593737/10000000)⟩],
    .empty⟩

theorem checked4528 : row4528.check Seed.band10.val.rho (Seed.band10.val.signs[3]'(by decide +kernel)) 6 := by decide +kernel

def row4529 : ProjectionRecord :=
  ⟨.defect,
    [⟨(393791/200000), (17221779/10000000), (1900477/500000)⟩],
    .empty⟩

theorem checked4529 : row4529.check Seed.band10.val.rho (Seed.band10.val.signs[3]'(by decide +kernel)) 7 := by decide +kernel

def row4530 : ProjectionRecord :=
  ⟨.defect,
    [⟨(19486821/10000000), (16867539/10000000), (37436487/10000000)⟩],
    .empty⟩

theorem checked4530 : row4530.check Seed.band10.val.rho (Seed.band10.val.signs[3]'(by decide +kernel)) 8 := by decide +kernel

def row4531 : ProjectionRecord :=
  ⟨.defect,
    [⟨(19247469/10000000), (4123667/2500000), (2302517/625000)⟩],
    .empty⟩

theorem checked4531 : row4531.check Seed.band10.val.rho (Seed.band10.val.signs[3]'(by decide +kernel)) 9 := by decide +kernel

def row4532 : ProjectionRecord :=
  ⟨.defect,
    [⟨(474937/250000), (1612257/1000000), (18118377/5000000)⟩],
    .empty⟩

theorem checked4532 : row4532.check Seed.band10.val.rho (Seed.band10.val.signs[3]'(by decide +kernel)) 10 := by decide +kernel

def row4533 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2342457/1250000), (15753173/10000000), (8906923/2500000)⟩],
    .empty⟩

theorem checked4533 : row4533.check Seed.band10.val.rho (Seed.band10.val.signs[3]'(by decide +kernel)) 11 := by decide +kernel

def row4534 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3648057/2000000), (384667/250000), (17313737/5000000)⟩],
    .empty⟩

theorem checked4534 : row4534.check Seed.band10.val.rho (Seed.band10.val.signs[3]'(by decide +kernel)) 12 := by decide +kernel

def row4535 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3518001/2000000), (1502329/1000000), (16683613/5000000)⟩],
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

end Sharp.Seventeen.Projection
