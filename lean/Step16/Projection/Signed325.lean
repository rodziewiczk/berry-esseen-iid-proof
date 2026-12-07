module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row4550 : ProjectionRecord :=
  ⟨.defect,
    [⟨(20271847/10000000), (1313167/625000), (38756111/10000000)⟩],
    .empty⟩

theorem checked4550 : row4550.check Seed.band10.val.rho (Seed.band10.val.signs[5]'(by decide +kernel)) 0 := by decide +kernel

def row4551 : ProjectionRecord :=
  ⟨.defect,
    [⟨(806279/400000), (20485393/10000000), (9561003/2500000)⟩],
    .empty⟩

theorem checked4551 : row4551.check Seed.band10.val.rho (Seed.band10.val.signs[5]'(by decide +kernel)) 1 := by decide +kernel

def row4552 : ProjectionRecord :=
  ⟨.defect,
    [⟨(20062317/10000000), (9996281/5000000), (37736177/10000000)⟩],
    .empty⟩

theorem checked4552 : row4552.check Seed.band10.val.rho (Seed.band10.val.signs[5]'(by decide +kernel)) 2 := by decide +kernel

def row4553 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3988051/2000000), (19496027/10000000), (37205041/10000000)⟩],
    .empty⟩

theorem checked4553 : row4553.check Seed.band10.val.rho (Seed.band10.val.signs[5]'(by decide +kernel)) 3 := by decide +kernel

def row4554 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4940049/2500000), (18973077/10000000), (3663357/1000000)⟩],
    .empty⟩

theorem checked4554 : row4554.check Seed.band10.val.rho (Seed.band10.val.signs[5]'(by decide +kernel)) 4 := by decide +kernel

def row4555 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1956441/1000000), (18455389/10000000), (36047309/10000000)⟩],
    .empty⟩

theorem checked4555 : row4555.check Seed.band10.val.rho (Seed.band10.val.signs[5]'(by decide +kernel)) 5 := by decide +kernel

def row4556 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9690321/5000000), (8981647/5000000), (35462893/10000000)⟩],
    .empty⟩

theorem checked4556 : row4556.check Seed.band10.val.rho (Seed.band10.val.signs[5]'(by decide +kernel)) 6 := by decide +kernel

def row4557 : ProjectionRecord :=
  ⟨.defect,
    [⟨(76571/40000), (8731969/5000000), (34842379/10000000)⟩],
    .empty⟩

theorem checked4557 : row4557.check Seed.band10.val.rho (Seed.band10.val.signs[5]'(by decide +kernel)) 7 := by decide +kernel

def row4558 : ProjectionRecord :=
  ⟨.defect,
    [⟨(18891011/10000000), (678847/400000), (34209603/10000000)⟩],
    .empty⟩

theorem checked4558 : row4558.check Seed.band10.val.rho (Seed.band10.val.signs[5]'(by decide +kernel)) 8 := by decide +kernel

def row4559 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4654831/2500000), (8239611/5000000), (33561383/10000000)⟩],
    .empty⟩

theorem checked4559 : row4559.check Seed.band10.val.rho (Seed.band10.val.signs[5]'(by decide +kernel)) 9 := by decide +kernel

def row4560 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9149597/5000000), (3193579/2000000), (6576307/2000000)⟩],
    .empty⟩

theorem checked4560 : row4560.check Seed.band10.val.rho (Seed.band10.val.signs[5]'(by decide +kernel)) 10 := by decide +kernel

def row4561 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8999281/5000000), (387117/250000), (1006549/312500)⟩],
    .empty⟩

theorem checked4561 : row4561.check Seed.band10.val.rho (Seed.band10.val.signs[5]'(by decide +kernel)) 11 := by decide +kernel

def row4562 : ProjectionRecord :=
  ⟨.defect,
    [⟨(17531263/10000000), (3751569/2500000), (3910539/1250000)⟩],
    .empty⟩

theorem checked4562 : row4562.check Seed.band10.val.rho (Seed.band10.val.signs[5]'(by decide +kernel)) 12 := by decide +kernel

def row4563 : ProjectionRecord :=
  ⟨.defect,
    [⟨(16729329/10000000), (3627863/2500000), (7462169/2500000)⟩],
    .empty⟩

theorem checked4563 : row4563.check Seed.band10.val.rho (Seed.band10.val.signs[5]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed325 : SignedCertificate Seed.band10.val.rho
    (Seed.band10.val.signs[5]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row4550, checked4550⟩
  | ⟨1, _⟩ => ⟨row4551, checked4551⟩
  | ⟨2, _⟩ => ⟨row4552, checked4552⟩
  | ⟨3, _⟩ => ⟨row4553, checked4553⟩
  | ⟨4, _⟩ => ⟨row4554, checked4554⟩
  | ⟨5, _⟩ => ⟨row4555, checked4555⟩
  | ⟨6, _⟩ => ⟨row4556, checked4556⟩
  | ⟨7, _⟩ => ⟨row4557, checked4557⟩
  | ⟨8, _⟩ => ⟨row4558, checked4558⟩
  | ⟨9, _⟩ => ⟨row4559, checked4559⟩
  | ⟨10, _⟩ => ⟨row4560, checked4560⟩
  | ⟨11, _⟩ => ⟨row4561, checked4561⟩
  | ⟨12, _⟩ => ⟨row4562, checked4562⟩
  | ⟨13, _⟩ => ⟨row4563, checked4563⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step16.Projection
