module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row4578 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8898353/5000000), (4282047/2000000), (7019067/2000000)⟩],
    .empty⟩

theorem checked4578 : row4578.check Seed.band10.val.rho (Seed.band10.val.signs[7]'(by decide +kernel)) 0 := by decide +kernel

def row4579 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2229651/1250000), (260957/125000), (4343233/1250000)⟩],
    .empty⟩

theorem checked4579 : row4579.check Seed.band10.val.rho (Seed.band10.val.signs[7]'(by decide +kernel)) 1 := by decide +kernel

def row4580 : ProjectionRecord :=
  ⟨.defect,
    [⟨(17765537/10000000), (2534729/1250000), (34309039/10000000)⟩],
    .empty⟩

theorem checked4580 : row4580.check Seed.band10.val.rho (Seed.band10.val.signs[7]'(by decide +kernel)) 2 := by decide +kernel

def row4581 : ProjectionRecord :=
  ⟨.defect,
    [⟨(885353/500000), (19710439/10000000), (33864461/10000000)⟩],
    .empty⟩

theorem checked4581 : row4581.check Seed.band10.val.rho (Seed.band10.val.signs[7]'(by decide +kernel)) 3 := by decide +kernel

def row4582 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3522841/2000000), (19138379/10000000), (8346113/2500000)⟩],
    .empty⟩

theorem checked4582 : row4582.check Seed.band10.val.rho (Seed.band10.val.signs[7]'(by decide +kernel)) 4 := by decide +kernel

def row4583 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3491301/2000000), (1158693/625000), (16426153/5000000)⟩],
    .empty⟩

theorem checked4583 : row4583.check Seed.band10.val.rho (Seed.band10.val.signs[7]'(by decide +kernel)) 5 := by decide +kernel

def row4584 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8656223/5000000), (17971637/10000000), (4039571/1250000)⟩],
    .empty⟩

theorem checked4584 : row4584.check Seed.band10.val.rho (Seed.band10.val.signs[7]'(by decide +kernel)) 6 := by decide +kernel

def row4585 : ProjectionRecord :=
  ⟨.defect,
    [⟨(17102017/10000000), (3475939/2000000), (31730417/10000000)⟩],
    .empty⟩

theorem checked4585 : row4585.check Seed.band10.val.rho (Seed.band10.val.signs[7]'(by decide +kernel)) 7 := by decide +kernel

def row4586 : ProjectionRecord :=
  ⟨.defect,
    [⟨(210843/125000), (16807231/10000000), (31120123/10000000)⟩],
    .empty⟩

theorem checked4586 : row4586.check Seed.band10.val.rho (Seed.band10.val.signs[7]'(by decide +kernel)) 8 := by decide +kernel

def row4587 : ProjectionRecord :=
  ⟨.defect,
    [⟨(16613377/10000000), (16240547/10000000), (15244623/5000000)⟩],
    .empty⟩

theorem checked4587 : row4587.check Seed.band10.val.rho (Seed.band10.val.signs[7]'(by decide +kernel)) 9 := by decide +kernel

def row4588 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1629737/1000000), (978071/625000), (5962653/2000000)⟩],
    .empty⟩

theorem checked4588 : row4588.check Seed.band10.val.rho (Seed.band10.val.signs[7]'(by decide +kernel)) 10 := by decide +kernel

def row4589 : ProjectionRecord :=
  ⟨.defect,
    [⟨(800091/500000), (3772893/2500000), (29141637/10000000)⟩],
    .empty⟩

theorem checked4589 : row4589.check Seed.band10.val.rho (Seed.band10.val.signs[7]'(by decide +kernel)) 11 := by decide +kernel

def row4590 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7796723/5000000), (14512779/10000000), (14168583/5000000)⟩],
    .empty⟩

theorem checked4590 : row4590.check Seed.band10.val.rho (Seed.band10.val.signs[7]'(by decide +kernel)) 12 := by decide +kernel

def row4591 : ProjectionRecord :=
  ⟨.defect,
    [⟨(14823067/10000000), (6983747/5000000), (26892303/10000000)⟩],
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

end Sharp.Step16.Projection
