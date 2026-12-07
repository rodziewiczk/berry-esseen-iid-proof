module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row4578 : ProjectionRecord :=
  ⟨.defect,
    [⟨(15427611/10000000), (5270243/2500000), (34823777/10000000)⟩],
    .empty⟩

theorem checked4578 : row4578.check Seed.band10.val.rho (Seed.band10.val.signs[7]'(by decide +kernel)) 0 := by decide +kernel

def row4579 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1546203/1000000), (20549999/10000000), (34477357/10000000)⟩],
    .empty⟩

theorem checked4579 : row4579.check Seed.band10.val.rho (Seed.band10.val.signs[7]'(by decide +kernel)) 1 := by decide +kernel

def row4580 : ProjectionRecord :=
  ⟨.defect,
    [⟨(15406903/10000000), (9980783/5000000), (34049771/10000000)⟩],
    .empty⟩

theorem checked4580 : row4580.check Seed.band10.val.rho (Seed.band10.val.signs[7]'(by decide +kernel)) 2 := by decide +kernel

def row4581 : ProjectionRecord :=
  ⟨.defect,
    [⟨(15357799/10000000), (9699961/5000000), (33610383/10000000)⟩],
    .empty⟩

theorem checked4581 : row4581.check Seed.band10.val.rho (Seed.band10.val.signs[7]'(by decide +kernel)) 3 := by decide +kernel

def row4582 : ProjectionRecord :=
  ⟨.defect,
    [⟨(15279561/10000000), (9417313/5000000), (16568087/5000000)⟩],
    .empty⟩

theorem checked4582 : row4582.check Seed.band10.val.rho (Seed.band10.val.signs[7]'(by decide +kernel)) 4 := by decide +kernel

def row4583 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1893483/1250000), (18245049/10000000), (16306049/5000000)⟩],
    .empty⟩

theorem checked4583 : row4583.check Seed.band10.val.rho (Seed.band10.val.signs[7]'(by decide +kernel)) 5 := by decide +kernel

def row4584 : ProjectionRecord :=
  ⟨.defect,
    [⟨(751147/500000), (8841559/5000000), (8020183/2500000)⟩],
    .empty⟩

theorem checked4584 : row4584.check Seed.band10.val.rho (Seed.band10.val.signs[7]'(by decide +kernel)) 6 := by decide +kernel

def row4585 : ProjectionRecord :=
  ⟨.defect,
    [⟨(14844379/10000000), (17110163/10000000), (31502017/10000000)⟩],
    .empty⟩

theorem checked4585 : row4585.check Seed.band10.val.rho (Seed.band10.val.signs[7]'(by decide +kernel)) 7 := by decide +kernel

def row4586 : ProjectionRecord :=
  ⟨.defect,
    [⟨(146443/100000), (3309329/2000000), (7724707/2500000)⟩],
    .empty⟩

theorem checked4586 : row4586.check Seed.band10.val.rho (Seed.band10.val.signs[7]'(by decide +kernel)) 8 := by decide +kernel

def row4587 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2885159/2000000), (7993969/5000000), (30274059/10000000)⟩],
    .empty⟩

theorem checked4587 : row4587.check Seed.band10.val.rho (Seed.band10.val.signs[7]'(by decide +kernel)) 9 := by decide +kernel

def row4588 : ProjectionRecord :=
  ⟨.defect,
    [⟨(14158083/10000000), (15408723/10000000), (14803811/5000000)⟩],
    .empty⟩

theorem checked4588 : row4588.check Seed.band10.val.rho (Seed.band10.val.signs[7]'(by decide +kernel)) 10 := by decide +kernel

def row4589 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3475673/2500000), (742947/500000), (5788321/2000000)⟩],
    .empty⟩

theorem checked4589 : row4589.check Seed.band10.val.rho (Seed.band10.val.signs[7]'(by decide +kernel)) 11 := by decide +kernel

def row4590 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2710519/2000000), (3572959/2500000), (879551/312500)⟩],
    .empty⟩

theorem checked4590 : row4590.check Seed.band10.val.rho (Seed.band10.val.signs[7]'(by decide +kernel)) 12 := by decide +kernel

def row4591 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2575297/2000000), (13754177/10000000), (6675849/2500000)⟩],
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

end Sharp.Eighteen.Projection
