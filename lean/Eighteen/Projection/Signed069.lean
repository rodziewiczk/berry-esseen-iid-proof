module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row966 : ProjectionRecord :=
  ⟨.defect,
    [⟨(746031/1250000), (14421433/10000000), (10511411/5000000)⟩],
    .empty⟩

theorem checked966 : row966.check Seed.band02.val.rho (Seed.band02.val.signs[5]'(by decide +kernel)) 0 := by decide +kernel

def row967 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5974241/10000000), (2869369/2000000), (20993803/10000000)⟩],
    .empty⟩

theorem checked967 : row967.check Seed.band02.val.rho (Seed.band02.val.signs[5]'(by decide +kernel)) 1 := by decide +kernel

def row968 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5978961/10000000), (221719/156250), (5240131/2500000)⟩],
    .empty⟩

theorem checked968 : row968.check Seed.band02.val.rho (Seed.band02.val.signs[5]'(by decide +kernel)) 2 := by decide +kernel

def row969 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5958433/10000000), (14000187/10000000), (20894193/10000000)⟩],
    .empty⟩

theorem checked969 : row969.check Seed.band02.val.rho (Seed.band02.val.signs[5]'(by decide +kernel)) 3 := by decide +kernel

def row970 : ProjectionRecord :=
  ⟨.defect,
    [⟨(596059/1000000), (3460977/2500000), (20852669/10000000)⟩],
    .empty⟩

theorem checked970 : row970.check Seed.band02.val.rho (Seed.band02.val.signs[5]'(by decide +kernel)) 4 := by decide +kernel

def row971 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5961459/10000000), (6843963/5000000), (4161413/2000000)⟩],
    .empty⟩

theorem checked971 : row971.check Seed.band02.val.rho (Seed.band02.val.signs[5]'(by decide +kernel)) 5 := by decide +kernel

def row972 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5961037/10000000), (2706453/2000000), (20757441/10000000)⟩],
    .empty⟩

theorem checked972 : row972.check Seed.band02.val.rho (Seed.band02.val.signs[5]'(by decide +kernel)) 6 := by decide +kernel

def row973 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2971069/5000000), (2670627/2000000), (20683377/10000000)⟩],
    .empty⟩

theorem checked973 : row973.check Seed.band02.val.rho (Seed.band02.val.signs[5]'(by decide +kernel)) 7 := by decide +kernel

def row974 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1187827/2000000), (825243/625000), (20625951/10000000)⟩],
    .empty⟩

theorem checked974 : row974.check Seed.band02.val.rho (Seed.band02.val.signs[5]'(by decide +kernel)) 8 := by decide +kernel

def row975 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1483711/2500000), (13055799/10000000), (4112937/2000000)⟩],
    .empty⟩

theorem checked975 : row975.check Seed.band02.val.rho (Seed.band02.val.signs[5]'(by decide +kernel)) 9 := by decide +kernel

def row976 : ProjectionRecord :=
  ⟨.defect,
    [⟨(184579/312500), (1609733/1250000), (20472691/10000000)⟩],
    .empty⟩

theorem checked976 : row976.check Seed.band02.val.rho (Seed.band02.val.signs[5]'(by decide +kernel)) 10 := by decide +kernel

def row977 : ProjectionRecord :=
  ⟨.defect,
    [⟨(737459/1250000), (6365229/5000000), (1275249/625000)⟩],
    .empty⟩

theorem checked977 : row977.check Seed.band02.val.rho (Seed.band02.val.signs[5]'(by decide +kernel)) 11 := by decide +kernel

def row978 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2945207/5000000), (1572927/1250000), (20327691/10000000)⟩],
    .empty⟩

theorem checked978 : row978.check Seed.band02.val.rho (Seed.band02.val.signs[5]'(by decide +kernel)) 12 := by decide +kernel

def row979 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1162303/2000000), (3103597/2500000), (10024023/5000000)⟩],
    .empty⟩

theorem checked979 : row979.check Seed.band02.val.rho (Seed.band02.val.signs[5]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed069 : SignedCertificate Seed.band02.val.rho
    (Seed.band02.val.signs[5]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row966, checked966⟩
  | ⟨1, _⟩ => ⟨row967, checked967⟩
  | ⟨2, _⟩ => ⟨row968, checked968⟩
  | ⟨3, _⟩ => ⟨row969, checked969⟩
  | ⟨4, _⟩ => ⟨row970, checked970⟩
  | ⟨5, _⟩ => ⟨row971, checked971⟩
  | ⟨6, _⟩ => ⟨row972, checked972⟩
  | ⟨7, _⟩ => ⟨row973, checked973⟩
  | ⟨8, _⟩ => ⟨row974, checked974⟩
  | ⟨9, _⟩ => ⟨row975, checked975⟩
  | ⟨10, _⟩ => ⟨row976, checked976⟩
  | ⟨11, _⟩ => ⟨row977, checked977⟩
  | ⟨12, _⟩ => ⟨row978, checked978⟩
  | ⟨13, _⟩ => ⟨row979, checked979⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Eighteen.Projection
