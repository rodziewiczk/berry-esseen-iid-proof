module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row4536 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4645429/2500000), (20203193/10000000), (8021349/2000000)⟩],
    .empty⟩

theorem checked4536 : row4536.check Seed.band10.val.rho (Seed.band10.val.signs[4]'(by decide +kernel)) 0 := by decide +kernel

def row4537 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2307279/1250000), (19749247/10000000), (9893349/2500000)⟩],
    .empty⟩

theorem checked4537 : row4537.check Seed.band10.val.rho (Seed.band10.val.signs[4]'(by decide +kernel)) 1 := by decide +kernel

def row4538 : ProjectionRecord :=
  ⟨.defect,
    [⟨(18349941/10000000), (19322443/10000000), (1561813/400000)⟩],
    .empty⟩

theorem checked4538 : row4538.check Seed.band10.val.rho (Seed.band10.val.signs[4]'(by decide +kernel)) 2 := by decide +kernel

def row4539 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4555667/2500000), (2361641/1250000), (19250117/5000000)⟩],
    .empty⟩

theorem checked4539 : row4539.check Seed.band10.val.rho (Seed.band10.val.signs[4]'(by decide +kernel)) 3 := by decide +kernel

def row4540 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9027211/5000000), (18442637/10000000), (7584839/2000000)⟩],
    .empty⟩

theorem checked4540 : row4540.check Seed.band10.val.rho (Seed.band10.val.signs[4]'(by decide +kernel)) 4 := by decide +kernel

def row4541 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1116831/625000), (8998417/5000000), (18666779/5000000)⟩],
    .empty⟩

theorem checked4541 : row4541.check Seed.band10.val.rho (Seed.band10.val.signs[4]'(by decide +kernel)) 5 := by decide +kernel

def row4542 : ProjectionRecord :=
  ⟨.defect,
    [⟨(17697641/10000000), (17585157/10000000), (36748507/10000000)⟩],
    .empty⟩

theorem checked4542 : row4542.check Seed.band10.val.rho (Seed.band10.val.signs[4]'(by decide +kernel)) 6 := by decide +kernel

def row4543 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3497493/2000000), (17154457/10000000), (36135329/10000000)⟩],
    .empty⟩

theorem checked4543 : row4543.check Seed.band10.val.rho (Seed.band10.val.signs[4]'(by decide +kernel)) 7 := by decide +kernel

def row4544 : ProjectionRecord :=
  ⟨.defect,
    [⟨(17262849/10000000), (16724171/10000000), (35510047/10000000)⟩],
    .empty⟩

theorem checked4544 : row4544.check Seed.band10.val.rho (Seed.band10.val.signs[4]'(by decide +kernel)) 8 := by decide +kernel

def row4545 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4256659/2500000), (40741/25000), (1394989/400000)⟩],
    .empty⟩

theorem checked4545 : row4545.check Seed.band10.val.rho (Seed.band10.val.signs[4]'(by decide +kernel)) 9 := by decide +kernel

def row4546 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3355907/2000000), (15871489/10000000), (17114999/5000000)⟩],
    .empty⟩

theorem checked4546 : row4546.check Seed.band10.val.rho (Seed.band10.val.signs[4]'(by decide +kernel)) 10 := by decide +kernel

def row4547 : ProjectionRecord :=
  ⟨.defect,
    [⟨(516321/312500), (15449779/10000000), (16788241/5000000)⟩],
    .empty⟩

theorem checked4547 : row4547.check Seed.band10.val.rho (Seed.band10.val.signs[4]'(by decide +kernel)) 11 := by decide +kernel

def row4548 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2004483/1250000), (7506129/5000000), (32551789/10000000)⟩],
    .empty⟩

theorem checked4548 : row4548.check Seed.band10.val.rho (Seed.band10.val.signs[4]'(by decide +kernel)) 12 := by decide +kernel

def row4549 : ProjectionRecord :=
  ⟨.defect,
    [⟨(15379521/10000000), (7299187/5000000), (31182839/10000000)⟩],
    .empty⟩

theorem checked4549 : row4549.check Seed.band10.val.rho (Seed.band10.val.signs[4]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed324 : SignedCertificate Seed.band10.val.rho
    (Seed.band10.val.signs[4]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row4536, checked4536⟩
  | ⟨1, _⟩ => ⟨row4537, checked4537⟩
  | ⟨2, _⟩ => ⟨row4538, checked4538⟩
  | ⟨3, _⟩ => ⟨row4539, checked4539⟩
  | ⟨4, _⟩ => ⟨row4540, checked4540⟩
  | ⟨5, _⟩ => ⟨row4541, checked4541⟩
  | ⟨6, _⟩ => ⟨row4542, checked4542⟩
  | ⟨7, _⟩ => ⟨row4543, checked4543⟩
  | ⟨8, _⟩ => ⟨row4544, checked4544⟩
  | ⟨9, _⟩ => ⟨row4545, checked4545⟩
  | ⟨10, _⟩ => ⟨row4546, checked4546⟩
  | ⟨11, _⟩ => ⟨row4547, checked4547⟩
  | ⟨12, _⟩ => ⟨row4548, checked4548⟩
  | ⟨13, _⟩ => ⟨row4549, checked4549⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Eighteen.Projection
