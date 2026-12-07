module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row4130 : ProjectionRecord :=
  ⟨.defect,
    [⟨(13916419/10000000), (4051847/2000000), (33016949/10000000)⟩],
    .empty⟩

theorem checked4130 : row4130.check Seed.band09.val.rho (Seed.band09.val.signs[7]'(by decide +kernel)) 0 := by decide +kernel

def row4131 : ProjectionRecord :=
  ⟨.defect,
    [⟨(13923323/10000000), (19749253/10000000), (32712141/10000000)⟩],
    .empty⟩

theorem checked4131 : row4131.check Seed.band09.val.rho (Seed.band09.val.signs[7]'(by decide +kernel)) 1 := by decide +kernel

def row4132 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1390549/1000000), (9617249/5000000), (16185651/5000000)⟩],
    .empty⟩

theorem checked4132 : row4132.check Seed.band09.val.rho (Seed.band09.val.signs[7]'(by decide +kernel)) 2 := by decide +kernel

def row4133 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6934021/5000000), (18720151/10000000), (7999987/2500000)⟩],
    .empty⟩

theorem checked4133 : row4133.check Seed.band09.val.rho (Seed.band09.val.signs[7]'(by decide +kernel)) 3 := by decide +kernel

def row4134 : ProjectionRecord :=
  ⟨.defect,
    [⟨(13806831/10000000), (18202759/10000000), (1974783/625000)⟩],
    .empty⟩

theorem checked4134 : row4134.check Seed.band09.val.rho (Seed.band09.val.signs[7]'(by decide +kernel)) 4 := by decide +kernel

def row4135 : ProjectionRecord :=
  ⟨.defect,
    [⟨(13726711/10000000), (17686983/10000000), (31165949/10000000)⟩],
    .empty⟩

theorem checked4135 : row4135.check Seed.band09.val.rho (Seed.band09.val.signs[7]'(by decide +kernel)) 5 := by decide +kernel

def row4136 : ProjectionRecord :=
  ⟨.defect,
    [⟨(543903/400000), (85729/50000), (767191/250000)⟩],
    .empty⟩

theorem checked4136 : row4136.check Seed.band09.val.rho (Seed.band09.val.signs[7]'(by decide +kernel)) 6 := by decide +kernel

def row4137 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6724779/5000000), (8309857/5000000), (3773073/1250000)⟩],
    .empty⟩

theorem checked4137 : row4137.check Seed.band09.val.rho (Seed.band09.val.signs[7]'(by decide +kernel)) 7 := by decide +kernel

def row4138 : ProjectionRecord :=
  ⟨.defect,
    [⟨(13310783/10000000), (8062519/5000000), (29677847/10000000)⟩],
    .empty⟩

theorem checked4138 : row4138.check Seed.band09.val.rho (Seed.band09.val.signs[7]'(by decide +kernel)) 8 := by decide +kernel

def row4139 : ProjectionRecord :=
  ⟨.defect,
    [⟨(820427/625000), (15608689/10000000), (1165163/400000)⟩],
    .empty⟩

theorem checked4139 : row4139.check Seed.band09.val.rho (Seed.band09.val.signs[7]'(by decide +kernel)) 9 := by decide +kernel

def row4140 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12926579/10000000), (7547783/5000000), (3569963/1250000)⟩],
    .empty⟩

theorem checked4140 : row4140.check Seed.band09.val.rho (Seed.band09.val.signs[7]'(by decide +kernel)) 10 := by decide +kernel

def row4141 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12712257/10000000), (2917477/2000000), (5594379/2000000)⟩],
    .empty⟩

theorem checked4141 : row4141.check Seed.band09.val.rho (Seed.band09.val.signs[7]'(by decide +kernel)) 11 := by decide +kernel

def row4142 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3111561/2500000), (7041279/5000000), (3411769/1250000)⟩],
    .empty⟩

theorem checked4142 : row4142.check Seed.band09.val.rho (Seed.band09.val.signs[7]'(by decide +kernel)) 12 := by decide +kernel

def row4143 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2961581/2500000), (1695331/1250000), (6495233/2500000)⟩],
    .empty⟩

theorem checked4143 : row4143.check Seed.band09.val.rho (Seed.band09.val.signs[7]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed295 : SignedCertificate Seed.band09.val.rho
    (Seed.band09.val.signs[7]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row4130, checked4130⟩
  | ⟨1, _⟩ => ⟨row4131, checked4131⟩
  | ⟨2, _⟩ => ⟨row4132, checked4132⟩
  | ⟨3, _⟩ => ⟨row4133, checked4133⟩
  | ⟨4, _⟩ => ⟨row4134, checked4134⟩
  | ⟨5, _⟩ => ⟨row4135, checked4135⟩
  | ⟨6, _⟩ => ⟨row4136, checked4136⟩
  | ⟨7, _⟩ => ⟨row4137, checked4137⟩
  | ⟨8, _⟩ => ⟨row4138, checked4138⟩
  | ⟨9, _⟩ => ⟨row4139, checked4139⟩
  | ⟨10, _⟩ => ⟨row4140, checked4140⟩
  | ⟨11, _⟩ => ⟨row4141, checked4141⟩
  | ⟨12, _⟩ => ⟨row4142, checked4142⟩
  | ⟨13, _⟩ => ⟨row4143, checked4143⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Eighteen.Projection
