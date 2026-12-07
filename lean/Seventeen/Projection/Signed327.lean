module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row4578 : ProjectionRecord :=
  ⟨.defect,
    [⟨(16524921/10000000), (21232289/10000000), (17474211/5000000)⟩],
    .empty⟩

theorem checked4578 : row4578.check Seed.band10.val.rho (Seed.band10.val.signs[7]'(by decide +kernel)) 0 := by decide +kernel

def row4579 : ProjectionRecord :=
  ⟨.defect,
    [⟨(16562149/10000000), (5175019/2500000), (17300301/5000000)⟩],
    .empty⟩

theorem checked4579 : row4579.check Seed.band10.val.rho (Seed.band10.val.signs[7]'(by decide +kernel)) 1 := by decide +kernel

def row4580 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8249799/5000000), (10053431/5000000), (34168739/10000000)⟩],
    .empty⟩

theorem checked4580 : row4580.check Seed.band10.val.rho (Seed.band10.val.signs[7]'(by decide +kernel)) 2 := by decide +kernel

def row4581 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8223103/5000000), (390851/200000), (674539/200000)⟩],
    .empty⟩

theorem checked4581 : row4581.check Seed.band10.val.rho (Seed.band10.val.signs[7]'(by decide +kernel)) 3 := by decide +kernel

def row4582 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8180641/5000000), (9487061/5000000), (2078129/625000)⟩],
    .empty⟩

theorem checked4582 : row4582.check Seed.band10.val.rho (Seed.band10.val.signs[7]'(by decide +kernel)) 4 := by decide +kernel

def row4583 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4054427/2500000), (4595009/2500000), (32722253/10000000)⟩],
    .empty⟩

theorem checked4583 : row4583.check Seed.band10.val.rho (Seed.band10.val.signs[7]'(by decide +kernel)) 5 := by decide +kernel

def row4584 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1608391/1000000), (17815541/10000000), (16094431/5000000)⟩],
    .empty⟩

theorem checked4584 : row4584.check Seed.band10.val.rho (Seed.band10.val.signs[7]'(by decide +kernel)) 6 := by decide +kernel

def row4585 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1986339/1250000), (17233803/10000000), (6321341/2000000)⟩],
    .empty⟩

theorem checked4585 : row4585.check Seed.band10.val.rho (Seed.band10.val.signs[7]'(by decide +kernel)) 7 := by decide +kernel

def row4586 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7837379/5000000), (8333067/5000000), (31000227/10000000)⟩],
    .empty⟩

theorem checked4586 : row4586.check Seed.band10.val.rho (Seed.band10.val.signs[7]'(by decide +kernel)) 8 := by decide +kernel

def row4587 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1929977/1250000), (3220743/2000000), (15186311/5000000)⟩],
    .empty⟩

theorem checked4587 : row4587.check Seed.band10.val.rho (Seed.band10.val.signs[7]'(by decide +kernel)) 9 := by decide +kernel

def row4588 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1893743/1250000), (121241/78125), (29701771/10000000)⟩],
    .empty⟩

theorem checked4588 : row4588.check Seed.band10.val.rho (Seed.band10.val.signs[7]'(by decide +kernel)) 10 := by decide +kernel

def row4589 : ProjectionRecord :=
  ⟨.defect,
    [⟨(14875949/10000000), (2993089/2000000), (14516573/5000000)⟩],
    .empty⟩

theorem checked4589 : row4589.check Seed.band10.val.rho (Seed.band10.val.signs[7]'(by decide +kernel)) 11 := by decide +kernel

def row4590 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1812373/1250000), (14392929/10000000), (7058311/2500000)⟩],
    .empty⟩

theorem checked4590 : row4590.check Seed.band10.val.rho (Seed.band10.val.signs[7]'(by decide +kernel)) 12 := by decide +kernel

def row4591 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3444713/2500000), (3462931/2500000), (3348721/1250000)⟩],
    .empty⟩

theorem checked4591 : row4591.check Seed.band10.val.rho (Seed.band10.val.signs[7]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed327 : SignedCertificate Seed.band10.val.rho
    (Seed.band10.val.signs[7]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row4578, checked4578⟩
  | ⟨1, _⟩ => ⟨row4579, checked4579⟩
  | ⟨2, _⟩ => ⟨row4580, checked4580⟩
  | ⟨3, _⟩ => ⟨row4581, checked4581⟩
  | ⟨4, _⟩ => ⟨row4582, checked4582⟩
  | ⟨5, _⟩ => ⟨row4583, checked4583⟩
  | ⟨6, _⟩ => ⟨row4584, checked4584⟩
  | ⟨7, _⟩ => ⟨row4585, checked4585⟩
  | ⟨8, _⟩ => ⟨row4586, checked4586⟩
  | ⟨9, _⟩ => ⟨row4587, checked4587⟩
  | ⟨10, _⟩ => ⟨row4588, checked4588⟩
  | ⟨11, _⟩ => ⟨row4589, checked4589⟩
  | ⟨12, _⟩ => ⟨row4590, checked4590⟩
  | ⟨13, _⟩ => ⟨row4591, checked4591⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Seventeen.Projection
