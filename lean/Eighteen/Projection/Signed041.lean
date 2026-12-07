module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row574 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7331/20000), (1340601/1000000), (15270981/10000000)⟩],
    .empty⟩

theorem checked574 : row574.check Seed.band01.val.rho (Seed.band01.val.signs[9]'(by decide +kernel)) 0 := by decide +kernel

def row575 : ProjectionRecord :=
  ⟨.defect,
    [⟨(459127/1250000), (133333/100000), (15290313/10000000)⟩],
    .empty⟩

theorem checked575 : row575.check Seed.band01.val.rho (Seed.band01.val.signs[9]'(by decide +kernel)) 1 := by decide +kernel

def row576 : ProjectionRecord :=
  ⟨.defect,
    [⟨(183993/500000), (13184799/10000000), (7652961/5000000)⟩],
    .empty⟩

theorem checked576 : row576.check Seed.band01.val.rho (Seed.band01.val.signs[9]'(by decide +kernel)) 2 := by decide +kernel

def row577 : ProjectionRecord :=
  ⟨.defect,
    [⟨(737203/2000000), (6518149/5000000), (3829459/2500000)⟩],
    .empty⟩

theorem checked577 : row577.check Seed.band01.val.rho (Seed.band01.val.signs[9]'(by decide +kernel)) 3 := by decide +kernel

def row578 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3670013/10000000), (3213363/2500000), (15293999/10000000)⟩],
    .empty⟩

theorem checked578 : row578.check Seed.band01.val.rho (Seed.band01.val.signs[9]'(by decide +kernel)) 4 := by decide +kernel

def row579 : ProjectionRecord :=
  ⟨.defect,
    [⟨(229671/625000), (12704983/10000000), (15298719/10000000)⟩],
    .empty⟩

theorem checked579 : row579.check Seed.band01.val.rho (Seed.band01.val.signs[9]'(by decide +kernel)) 5 := by decide +kernel

def row580 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3678721/10000000), (12556583/10000000), (1912479/1250000)⟩],
    .empty⟩

theorem checked580 : row580.check Seed.band01.val.rho (Seed.band01.val.signs[9]'(by decide +kernel)) 6 := by decide +kernel

def row581 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3681953/10000000), (3102069/2500000), (1529737/1000000)⟩],
    .empty⟩

theorem checked581 : row581.check Seed.band01.val.rho (Seed.band01.val.signs[9]'(by decide +kernel)) 7 := by decide +kernel

def row582 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3684421/10000000), (12260087/10000000), (3058273/2000000)⟩],
    .empty⟩

theorem checked582 : row582.check Seed.band01.val.rho (Seed.band01.val.signs[9]'(by decide +kernel)) 8 := by decide +kernel

def row583 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1843057/5000000), (302801/250000), (3820463/2500000)⟩],
    .empty⟩

theorem checked583 : row583.check Seed.band01.val.rho (Seed.band01.val.signs[9]'(by decide +kernel)) 9 := by decide +kernel

def row584 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1843511/5000000), (11964167/10000000), (3053773/2000000)⟩],
    .empty⟩

theorem checked584 : row584.check Seed.band01.val.rho (Seed.band01.val.signs[9]'(by decide +kernel)) 10 := by decide +kernel

def row585 : ProjectionRecord :=
  ⟨.defect,
    [⟨(734141/2000000), (589877/500000), (15228293/10000000)⟩],
    .empty⟩

theorem checked585 : row585.check Seed.band01.val.rho (Seed.band01.val.signs[9]'(by decide +kernel)) 11 := by decide +kernel

def row586 : ProjectionRecord :=
  ⟨.defect,
    [⟨(183501/500000), (2914119/2500000), (7604261/5000000)⟩],
    .empty⟩

theorem checked586 : row586.check Seed.band01.val.rho (Seed.band01.val.signs[9]'(by decide +kernel)) 12 := by decide +kernel

def row587 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3645041/10000000), (11515577/10000000), (15078947/10000000)⟩],
    .empty⟩

theorem checked587 : row587.check Seed.band01.val.rho (Seed.band01.val.signs[9]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed041 : SignedCertificate Seed.band01.val.rho
    (Seed.band01.val.signs[9]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row574, checked574⟩
  | ⟨1, _⟩ => ⟨row575, checked575⟩
  | ⟨2, _⟩ => ⟨row576, checked576⟩
  | ⟨3, _⟩ => ⟨row577, checked577⟩
  | ⟨4, _⟩ => ⟨row578, checked578⟩
  | ⟨5, _⟩ => ⟨row579, checked579⟩
  | ⟨6, _⟩ => ⟨row580, checked580⟩
  | ⟨7, _⟩ => ⟨row581, checked581⟩
  | ⟨8, _⟩ => ⟨row582, checked582⟩
  | ⟨9, _⟩ => ⟨row583, checked583⟩
  | ⟨10, _⟩ => ⟨row584, checked584⟩
  | ⟨11, _⟩ => ⟨row585, checked585⟩
  | ⟨12, _⟩ => ⟨row586, checked586⟩
  | ⟨13, _⟩ => ⟨row587, checked587⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Eighteen.Projection
