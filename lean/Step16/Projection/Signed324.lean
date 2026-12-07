module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row4536 : ProjectionRecord :=
  ⟨.defect,
    [⟨(21402593/10000000), (20611157/10000000), (20223481/5000000)⟩],
    .empty⟩

theorem checked4536 : row4536.check Seed.band10.val.rho (Seed.band10.val.signs[4]'(by decide +kernel)) 0 := by decide +kernel

def row4537 : ProjectionRecord :=
  ⟨.defect,
    [⟨(21291313/10000000), (10084493/5000000), (39921531/10000000)⟩],
    .empty⟩

theorem checked4537 : row4537.check Seed.band10.val.rho (Seed.band10.val.signs[4]'(by decide +kernel)) 1 := by decide +kernel

def row4538 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2115633/1000000), (2465403/1250000), (19688889/5000000)⟩],
    .empty⟩

theorem checked4538 : row4538.check Seed.band10.val.rho (Seed.band10.val.signs[4]'(by decide +kernel)) 2 := by decide +kernel

def row4539 : ProjectionRecord :=
  ⟨.defect,
    [⟨(20966939/10000000), (19250999/10000000), (38798481/10000000)⟩],
    .empty⟩

theorem checked4539 : row4539.check Seed.band10.val.rho (Seed.band10.val.signs[4]'(by decide +kernel)) 3 := by decide +kernel

def row4540 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10382641/5000000), (18783861/10000000), (59701/15625)⟩],
    .empty⟩

theorem checked4540 : row4540.check Seed.band10.val.rho (Seed.band10.val.signs[4]'(by decide +kernel)) 4 := by decide +kernel

def row4541 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4115789/2000000), (18341997/10000000), (4703061/1250000)⟩],
    .empty⟩

theorem checked4541 : row4541.check Seed.band10.val.rho (Seed.band10.val.signs[4]'(by decide +kernel)) 5 := by decide +kernel

def row4542 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1271351/625000), (17885349/10000000), (9252027/2500000)⟩],
    .empty⟩

theorem checked4542 : row4542.check Seed.band10.val.rho (Seed.band10.val.signs[4]'(by decide +kernel)) 6 := by decide +kernel

def row4543 : ProjectionRecord :=
  ⟨.defect,
    [⟨(20093379/10000000), (1090033/625000), (36382897/10000000)⟩],
    .empty⟩

theorem checked4543 : row4543.check Seed.band10.val.rho (Seed.band10.val.signs[4]'(by decide +kernel)) 7 := by decide +kernel

def row4544 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9913963/5000000), (4248969/2500000), (35745457/10000000)⟩],
    .empty⟩

theorem checked4544 : row4544.check Seed.band10.val.rho (Seed.band10.val.signs[4]'(by decide +kernel)) 8 := by decide +kernel

def row4545 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9774861/5000000), (16554341/10000000), (35098541/10000000)⟩],
    .empty⟩

theorem checked4545 : row4545.check Seed.band10.val.rho (Seed.band10.val.signs[4]'(by decide +kernel)) 9 := by decide +kernel

def row4546 : ProjectionRecord :=
  ⟨.defect,
    [⟨(19259557/10000000), (8058121/5000000), (17221377/5000000)⟩],
    .empty⟩

theorem checked4546 : row4546.check Seed.band10.val.rho (Seed.band10.val.signs[4]'(by decide +kernel)) 10 := by decide +kernel

def row4547 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9479123/5000000), (15681899/10000000), (263896/78125)⟩],
    .empty⟩

theorem checked4547 : row4547.check Seed.band10.val.rho (Seed.band10.val.signs[4]'(by decide +kernel)) 11 := by decide +kernel

def row4548 : ProjectionRecord :=
  ⟨.defect,
    [⟨(18404409/10000000), (76149/50000), (6551593/2000000)⟩],
    .empty⟩

theorem checked4548 : row4548.check Seed.band10.val.rho (Seed.band10.val.signs[4]'(by decide +kernel)) 12 := by decide +kernel

def row4549 : ProjectionRecord :=
  ⟨.defect,
    [⟨(17648623/10000000), (14804373/10000000), (1254963/400000)⟩],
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

end Sharp.Step16.Projection
