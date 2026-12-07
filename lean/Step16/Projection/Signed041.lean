module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row574 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4273409/10000000), (680769/500000), (3094363/2000000)⟩],
    .empty⟩

theorem checked574 : row574.check Seed.band01.val.rho (Seed.band01.val.signs[9]'(by decide +kernel)) 0 := by decide +kernel

def row575 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4281869/10000000), (338557/250000), (7745151/5000000)⟩],
    .empty⟩

theorem checked575 : row575.check Seed.band01.val.rho (Seed.band01.val.signs[9]'(by decide +kernel)) 1 := by decide +kernel

def row576 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4289571/10000000), (3348427/2500000), (3876271/2500000)⟩],
    .empty⟩

theorem checked576 : row576.check Seed.band01.val.rho (Seed.band01.val.signs[9]'(by decide +kernel)) 2 := by decide +kernel

def row577 : ProjectionRecord :=
  ⟨.defect,
    [⟨(859299/2000000), (827821/625000), (1551619/1000000)⟩],
    .empty⟩

theorem checked577 : row577.check Seed.band01.val.rho (Seed.band01.val.signs[9]'(by decide +kernel)) 3 := by decide +kernel

def row578 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4274563/10000000), (6528707/5000000), (967937/625000)⟩],
    .empty⟩

theorem checked578 : row578.check Seed.band01.val.rho (Seed.band01.val.signs[9]'(by decide +kernel)) 4 := by decide +kernel

def row579 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4279871/10000000), (12908871/10000000), (15490957/10000000)⟩],
    .empty⟩

theorem checked579 : row579.check Seed.band01.val.rho (Seed.band01.val.signs[9]'(by decide +kernel)) 5 := by decide +kernel

def row580 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2142173/5000000), (3190099/2500000), (3872833/2500000)⟩],
    .empty⟩

theorem checked580 : row580.check Seed.band01.val.rho (Seed.band01.val.signs[9]'(by decide +kernel)) 6 := by decide +kernel

def row581 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4287971/10000000), (12612013/10000000), (15488151/10000000)⟩],
    .empty⟩

theorem checked581 : row581.check Seed.band01.val.rho (Seed.band01.val.signs[9]'(by decide +kernel)) 7 := by decide +kernel

def row582 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4290733/10000000), (97373/78125), (7740723/5000000)⟩],
    .empty⟩

theorem checked582 : row582.check Seed.band01.val.rho (Seed.band01.val.signs[9]'(by decide +kernel)) 8 := by decide +kernel

def row583 : ProjectionRecord :=
  ⟨.defect,
    [⟨(214631/500000), (12315613/10000000), (15471251/10000000)⟩,
     ⟨(589573/2000000), (7143911/10000000), (368869/400000)⟩],
    .empty⟩

theorem checked583 : row583.check Seed.band01.val.rho (Seed.band01.val.signs[9]'(by decide +kernel)) 9 := by decide +kernel

def row584 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4293621/10000000), (2433529/2000000), (15457601/10000000)⟩,
     ⟨(1470731/5000000), (220557/312500), (9206183/10000000)⟩],
    .empty⟩

theorem checked584 : row584.check Seed.band01.val.rho (Seed.band01.val.signs[9]'(by decide +kernel)) 10 := by decide +kernel

def row585 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4272759/10000000), (11990267/10000000), (1541361/1000000)⟩,
     ⟨(586799/2000000), (6969659/10000000), (9184729/10000000)⟩],
    .empty⟩

theorem checked585 : row585.check Seed.band01.val.rho (Seed.band01.val.signs[9]'(by decide +kernel)) 11 := by decide +kernel

def row586 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4271959/10000000), (236959/200000), (15393219/10000000)⟩,
     ⟨(2926757/10000000), (430213/625000), (4582703/5000000)⟩],
    .empty⟩

theorem checked586 : row586.check Seed.band01.val.rho (Seed.band01.val.signs[9]'(by decide +kernel)) 12 := by decide +kernel

def row587 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4243709/10000000), (468277/400000), (7631783/5000000)⟩,
     ⟨(2906479/10000000), (6793873/10000000), (4538177/5000000)⟩],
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

end Sharp.Step16.Projection
