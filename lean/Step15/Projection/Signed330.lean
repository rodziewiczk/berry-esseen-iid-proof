module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row4620 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7779601/5000000), (4365637/2000000), (29870367/10000000)⟩],
    .empty⟩

theorem checked4620 : row4620.check Seed.band10.val.rho (Seed.band10.val.signs[10]'(by decide +kernel)) 0 := by decide +kernel

def row4621 : ProjectionRecord :=
  ⟨.defect,
    [⟨(15738657/10000000), (21232109/10000000), (5962037/2000000)⟩],
    .empty⟩

theorem checked4621 : row4621.check Seed.band10.val.rho (Seed.band10.val.signs[10]'(by decide +kernel)) 1 := by decide +kernel

def row4622 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7916473/5000000), (5148399/2500000), (14831127/5000000)⟩],
    .empty⟩

theorem checked4622 : row4622.check Seed.band10.val.rho (Seed.band10.val.signs[10]'(by decide +kernel)) 2 := by decide +kernel

def row4623 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3985637/2500000), (19986597/10000000), (29492081/10000000)⟩],
    .empty⟩

theorem checked4623 : row4623.check Seed.band10.val.rho (Seed.band10.val.signs[10]'(by decide +kernel)) 3 := by decide +kernel

def row4624 : ProjectionRecord :=
  ⟨.defect,
    [⟨(15972749/10000000), (19345073/10000000), (14622823/5000000)⟩],
    .empty⟩

theorem checked4624 : row4624.check Seed.band10.val.rho (Seed.band10.val.signs[10]'(by decide +kernel)) 4 := by decide +kernel

def row4625 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7983667/5000000), (9350793/5000000), (7238141/2500000)⟩],
    .empty⟩

theorem checked4625 : row4625.check Seed.band10.val.rho (Seed.band10.val.signs[10]'(by decide +kernel)) 5 := by decide +kernel

def row4626 : ProjectionRecord :=
  ⟨.defect,
    [⟨(15920257/10000000), (18052901/10000000), (14305973/5000000)⟩],
    .empty⟩

theorem checked4626 : row4626.check Seed.band10.val.rho (Seed.band10.val.signs[10]'(by decide +kernel)) 6 := by decide +kernel

def row4627 : ProjectionRecord :=
  ⟨.defect,
    [⟨(247571/156250), (17409013/10000000), (28233703/10000000)⟩,
     ⟨(9942261/10000000), (5609987/5000000), (4370297/2500000)⟩],
    .empty⟩

theorem checked4627 : row4627.check Seed.band10.val.rho (Seed.band10.val.signs[10]'(by decide +kernel)) 7 := by decide +kernel

def row4628 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7864477/5000000), (670523/400000), (27813353/10000000)⟩,
     ⟨(2462643/2500000), (10806129/10000000), (1073063/625000)⟩],
    .empty⟩

theorem checked4628 : row4628.check Seed.band10.val.rho (Seed.band10.val.signs[10]'(by decide +kernel)) 8 := by decide +kernel

def row4629 : ProjectionRecord :=
  ⟨.defect,
    [⟨(15544553/10000000), (16115849/10000000), (27336241/10000000)⟩,
     ⟨(9734063/10000000), (1298427/1250000), (16810639/10000000)⟩],
    .empty⟩

theorem checked4629 : row4629.check Seed.band10.val.rho (Seed.band10.val.signs[10]'(by decide +kernel)) 9 := by decide +kernel

def row4630 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3831007/2500000), (15468713/10000000), (2682267/1000000)⟩,
     ⟨(4796689/5000000), (4982961/5000000), (8206981/5000000)⟩],
    .empty⟩

theorem checked4630 : row4630.check Seed.band10.val.rho (Seed.band10.val.signs[10]'(by decide +kernel)) 10 := by decide +kernel

def row4631 : ProjectionRecord :=
  ⟨.defect,
    [⟨(15074559/10000000), (7413361/5000000), (2627797/1000000)⟩,
     ⟨(4716027/5000000), (9545119/10000000), (15982841/10000000)⟩],
    .empty⟩

theorem checked4631 : row4631.check Seed.band10.val.rho (Seed.band10.val.signs[10]'(by decide +kernel)) 11 := by decide +kernel

def row4632 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2959549/2000000), (14191229/10000000), (12852047/5000000)⟩,
     ⟨(2312841/2500000), (4563369/5000000), (15518891/10000000)⟩],
    .empty⟩

theorem checked4632 : row4632.check Seed.band10.val.rho (Seed.band10.val.signs[10]'(by decide +kernel)) 12 := by decide +kernel

def row4633 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(14225009/10000000), (13607793/10000000), (1540127/625000)⟩],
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

end Sharp.Step15.Projection
