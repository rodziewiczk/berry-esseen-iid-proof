module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row574 : ProjectionRecord :=
  ⟨.defect,
    [⟨(986109/2500000), (13500563/10000000), (15361671/10000000)⟩],
    .empty⟩

theorem checked574 : row574.check Seed.band01.val.rho (Seed.band01.val.signs[9]'(by decide +kernel)) 0 := by decide +kernel

def row575 : ProjectionRecord :=
  ⟨.defect,
    [⟨(988099/2500000), (6713837/5000000), (7690309/5000000)⟩],
    .empty⟩

theorem checked575 : row575.check Seed.band01.val.rho (Seed.band01.val.signs[9]'(by decide +kernel)) 1 := by decide +kernel

def row576 : ProjectionRecord :=
  ⟨.defect,
    [⟨(989911/2500000), (6639569/5000000), (307917/200000)⟩],
    .empty⟩

theorem checked576 : row576.check Seed.band01.val.rho (Seed.band01.val.signs[9]'(by decide +kernel)) 2 := by decide +kernel

def row577 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3966161/10000000), (13130603/10000000), (15407397/10000000)⟩],
    .empty⟩

theorem checked577 : row577.check Seed.band01.val.rho (Seed.band01.val.signs[9]'(by decide +kernel)) 3 := by decide +kernel

def row578 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1973761/5000000), (12945491/10000000), (384527/250000)⟩],
    .empty⟩

theorem checked578 : row578.check Seed.band01.val.rho (Seed.band01.val.signs[9]'(by decide +kernel)) 4 := by decide +kernel

def row579 : ProjectionRecord :=
  ⟨.defect,
    [⟨(98813/250000), (2559397/2000000), (961591/625000)⟩],
    .empty⟩

theorem checked579 : row579.check Seed.band01.val.rho (Seed.band01.val.signs[9]'(by decide +kernel)) 5 := by decide +kernel

def row580 : ProjectionRecord :=
  ⟨.defect,
    [⟨(30912/78125), (12648549/10000000), (15386233/10000000)⟩],
    .empty⟩

theorem checked580 : row580.check Seed.band01.val.rho (Seed.band01.val.signs[9]'(by decide +kernel)) 6 := by decide +kernel

def row581 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3960153/10000000), (2500041/2000000), (15383443/10000000)⟩],
    .empty⟩

theorem checked581 : row581.check Seed.band01.val.rho (Seed.band01.val.signs[9]'(by decide +kernel)) 7 := by decide +kernel

def row582 : ProjectionRecord :=
  ⟨.defect,
    [⟨(99069/250000), (12351977/10000000), (15377119/10000000)⟩],
    .empty⟩

theorem checked582 : row582.check Seed.band01.val.rho (Seed.band01.val.signs[9]'(by decide +kernel)) 8 := by decide +kernel

def row583 : ProjectionRecord :=
  ⟨.defect,
    [⟨(792909/2000000), (12203889/10000000), (3073459/2000000)⟩],
    .empty⟩

theorem checked583 : row583.check Seed.band01.val.rho (Seed.band01.val.signs[9]'(by decide +kernel)) 9 := by decide +kernel

def row584 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3965497/10000000), (2411193/2000000), (7677003/5000000)⟩],
    .empty⟩

theorem checked584 : row584.check Seed.band01.val.rho (Seed.band01.val.signs[9]'(by decide +kernel)) 10 := by decide +kernel

def row585 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3947151/10000000), (11883931/10000000), (3827967/2500000)⟩],
    .empty⟩

theorem checked585 : row585.check Seed.band01.val.rho (Seed.band01.val.signs[9]'(by decide +kernel)) 11 := by decide +kernel

def row586 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(986603/2500000), (1467851/1250000), (7645907/5000000)⟩],
    .empty⟩

theorem checked586 : row586.check Seed.band01.val.rho (Seed.band01.val.signs[9]'(by decide +kernel)) 12 := by decide +kernel

def row587 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(3919899/10000000), (11601849/10000000), (15162201/10000000)⟩],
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

end Sharp.Seventeen.Projection
