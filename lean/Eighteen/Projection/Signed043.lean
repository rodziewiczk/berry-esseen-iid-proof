module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row602 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3166109/10000000), (830439/625000), (13824359/10000000)⟩],
    .empty⟩

theorem checked602 : row602.check Seed.band01.val.rho (Seed.band01.val.signs[11]'(by decide +kernel)) 0 := by decide +kernel

def row603 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1587199/5000000), (1320363/1000000), (2771717/2000000)⟩],
    .empty⟩

theorem checked603 : row603.check Seed.band01.val.rho (Seed.band01.val.signs[11]'(by decide +kernel)) 1 := by decide +kernel

def row604 : ProjectionRecord :=
  ⟨.defect,
    [⟨(159103/500000), (1630533/1250000), (6944303/5000000)⟩],
    .empty⟩

theorem checked604 : row604.check Seed.band01.val.rho (Seed.band01.val.signs[11]'(by decide +kernel)) 2 := by decide +kernel

def row605 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3189067/10000000), (12884753/10000000), (2782889/2000000)⟩],
    .empty⟩

theorem checked605 : row605.check Seed.band01.val.rho (Seed.band01.val.signs[11]'(by decide +kernel)) 3 := by decide +kernel

def row606 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3195393/10000000), (12725127/10000000), (13936127/10000000)⟩],
    .empty⟩

theorem checked606 : row606.check Seed.band01.val.rho (Seed.band01.val.signs[11]'(by decide +kernel)) 4 := by decide +kernel

def row607 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3179563/10000000), (1566241/1250000), (434991/312500)⟩],
    .empty⟩

theorem checked607 : row607.check Seed.band01.val.rho (Seed.band01.val.signs[11]'(by decide +kernel)) 5 := by decide +kernel

def row608 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1592227/5000000), (1237009/1000000), (6966643/5000000)⟩],
    .empty⟩

theorem checked608 : row608.check Seed.band01.val.rho (Seed.band01.val.signs[11]'(by decide +kernel)) 6 := by decide +kernel

def row609 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1594297/5000000), (488409/400000), (108928/78125)⟩],
    .empty⟩

theorem checked609 : row609.check Seed.band01.val.rho (Seed.band01.val.signs[11]'(by decide +kernel)) 7 := by decide +kernel

def row610 : ProjectionRecord :=
  ⟨.defect,
    [⟨(638393/2000000), (2410073/2000000), (174353/125000)⟩],
    .empty⟩

theorem checked610 : row610.check Seed.band01.val.rho (Seed.band01.val.signs[11]'(by decide +kernel)) 8 := by decide +kernel

def row611 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3194549/10000000), (11890539/10000000), (2789937/2000000)⟩],
    .empty⟩

theorem checked611 : row611.check Seed.band01.val.rho (Seed.band01.val.signs[11]'(by decide +kernel)) 9 := by decide +kernel

def row612 : ProjectionRecord :=
  ⟨.defect,
    [⟨(319633/1000000), (586539/500000), (3486789/2500000)⟩],
    .empty⟩

theorem checked612 : row612.check Seed.band01.val.rho (Seed.band01.val.signs[11]'(by decide +kernel)) 10 := by decide +kernel

def row613 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1598647/5000000), (11574459/10000000), (871293/625000)⟩],
    .empty⟩

theorem checked613 : row613.check Seed.band01.val.rho (Seed.band01.val.signs[11]'(by decide +kernel)) 11 := by decide +kernel

def row614 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3197429/10000000), (11421999/10000000), (6965159/5000000)⟩],
    .empty⟩

theorem checked614 : row614.check Seed.band01.val.rho (Seed.band01.val.signs[11]'(by decide +kernel)) 12 := by decide +kernel

def row615 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1580547/5000000), (5621569/5000000), (1724753/1250000)⟩],
    .empty⟩

theorem checked615 : row615.check Seed.band01.val.rho (Seed.band01.val.signs[11]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed043 : SignedCertificate Seed.band01.val.rho
    (Seed.band01.val.signs[11]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row602, checked602⟩
  | ⟨1, _⟩ => ⟨row603, checked603⟩
  | ⟨2, _⟩ => ⟨row604, checked604⟩
  | ⟨3, _⟩ => ⟨row605, checked605⟩
  | ⟨4, _⟩ => ⟨row606, checked606⟩
  | ⟨5, _⟩ => ⟨row607, checked607⟩
  | ⟨6, _⟩ => ⟨row608, checked608⟩
  | ⟨7, _⟩ => ⟨row609, checked609⟩
  | ⟨8, _⟩ => ⟨row610, checked610⟩
  | ⟨9, _⟩ => ⟨row611, checked611⟩
  | ⟨10, _⟩ => ⟨row612, checked612⟩
  | ⟨11, _⟩ => ⟨row613, checked613⟩
  | ⟨12, _⟩ => ⟨row614, checked614⟩
  | ⟨13, _⟩ => ⟨row615, checked615⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Eighteen.Projection
