module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row4620 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7148051/5000000), (10806921/5000000), (14831903/5000000)⟩],
    .empty⟩

theorem checked4620 : row4620.check Seed.band10.val.rho (Seed.band10.val.signs[10]'(by decide +kernel)) 0 := by decide +kernel

def row4621 : ProjectionRecord :=
  ⟨.defect,
    [⟨(14453667/10000000), (328423/156250), (29588907/10000000)⟩],
    .empty⟩

theorem checked4621 : row4621.check Seed.band10.val.rho (Seed.band10.val.signs[10]'(by decide +kernel)) 1 := by decide +kernel

def row4622 : ProjectionRecord :=
  ⟨.defect,
    [⟨(113553/78125), (20384481/10000000), (29427929/10000000)⟩],
    .empty⟩

theorem checked4622 : row4622.check Seed.band10.val.rho (Seed.band10.val.signs[10]'(by decide +kernel)) 2 := by decide +kernel

def row4623 : ProjectionRecord :=
  ⟨.defect,
    [⟨(182819/125000), (19778583/10000000), (29241653/10000000)⟩],
    .empty⟩

theorem checked4623 : row4623.check Seed.band10.val.rho (Seed.band10.val.signs[10]'(by decide +kernel)) 3 := by decide +kernel

def row4624 : ProjectionRecord :=
  ⟨.defect,
    [⟨(457637/312500), (19140027/10000000), (28980231/10000000)⟩],
    .empty⟩

theorem checked4624 : row4624.check Seed.band10.val.rho (Seed.band10.val.signs[10]'(by decide +kernel)) 4 := by decide +kernel

def row4625 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7314729/5000000), (2312427/1250000), (28671613/10000000)⟩],
    .empty⟩

theorem checked4625 : row4625.check Seed.band10.val.rho (Seed.band10.val.signs[10]'(by decide +kernel)) 5 := by decide +kernel

def row4626 : ProjectionRecord :=
  ⟨.defect,
    [⟨(14576197/10000000), (8927117/5000000), (14157783/5000000)⟩],
    .empty⟩

theorem checked4626 : row4626.check Seed.band10.val.rho (Seed.band10.val.signs[10]'(by decide +kernel)) 6 := by decide +kernel

def row4627 : ProjectionRecord :=
  ⟨.defect,
    [⟨(724747/500000), (4303273/2500000), (279209/100000)⟩],
    .empty⟩

theorem checked4627 : row4627.check Seed.band10.val.rho (Seed.band10.val.signs[10]'(by decide +kernel)) 7 := by decide +kernel

def row4628 : ProjectionRecord :=
  ⟨.defect,
    [⟨(573637/400000), (16550251/10000000), (27461871/10000000)⟩],
    .empty⟩

theorem checked4628 : row4628.check Seed.band10.val.rho (Seed.band10.val.signs[10]'(by decide +kernel)) 8 := by decide +kernel

def row4629 : ProjectionRecord :=
  ⟨.defect,
    [⟨(221207/156250), (15904849/10000000), (5393423/2000000)⟩],
    .empty⟩

theorem checked4629 : row4629.check Seed.band10.val.rho (Seed.band10.val.signs[10]'(by decide +kernel)) 9 := by decide +kernel

def row4630 : ProjectionRecord :=
  ⟨.defect,
    [⟨(13984017/10000000), (955739/625000), (1653921/625000)⟩],
    .empty⟩

theorem checked4630 : row4630.check Seed.band10.val.rho (Seed.band10.val.signs[10]'(by decide +kernel)) 10 := by decide +kernel

def row4631 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3427377/2500000), (7314669/5000000), (12940587/5000000)⟩,
     ⟨(8556609/10000000), (936977/1000000), (1928397/1250000)⟩],
    .empty⟩

theorem checked4631 : row4631.check Seed.band10.val.rho (Seed.band10.val.signs[10]'(by decide +kernel)) 11 := by decide +kernel

def row4632 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(13444851/10000000), (3499767/2500000), (5058371/2000000)⟩],
    .empty⟩

theorem checked4632 : row4632.check Seed.band10.val.rho (Seed.band10.val.signs[10]'(by decide +kernel)) 12 := by decide +kernel

def row4633 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(12897581/10000000), (6710527/5000000), (12097491/5000000)⟩],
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

end Sharp.Step16.Projection
