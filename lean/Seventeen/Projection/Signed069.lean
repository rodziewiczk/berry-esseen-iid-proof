module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row966 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6394711/10000000), (3628621/2500000), (2110651/1000000)⟩],
    .empty⟩

theorem checked966 : row966.check Seed.band02.val.rho (Seed.band02.val.signs[5]'(by decide +kernel)) 0 := by decide +kernel

def row967 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3200543/5000000), (3609909/2500000), (10538577/5000000)⟩],
    .empty⟩

theorem checked967 : row967.check Seed.band02.val.rho (Seed.band02.val.signs[5]'(by decide +kernel)) 1 := by decide +kernel

def row968 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6406111/10000000), (14282611/10000000), (10521773/5000000)⟩],
    .empty⟩

theorem checked968 : row968.check Seed.band02.val.rho (Seed.band02.val.signs[5]'(by decide +kernel)) 2 := by decide +kernel

def row969 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6382589/10000000), (7045233/5000000), (20975007/10000000)⟩],
    .empty⟩

theorem checked969 : row969.check Seed.band02.val.rho (Seed.band02.val.signs[5]'(by decide +kernel)) 3 := by decide +kernel

def row970 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6384897/10000000), (1393399/1000000), (2616647/1250000)⟩],
    .empty⟩

theorem checked970 : row970.check Seed.band02.val.rho (Seed.band02.val.signs[5]'(by decide +kernel)) 4 := by decide +kernel

def row971 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3192919/5000000), (861113/625000), (10443637/5000000)⟩],
    .empty⟩

theorem checked971 : row971.check Seed.band02.val.rho (Seed.band02.val.signs[5]'(by decide +kernel)) 5 := by decide +kernel

def row972 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6385411/10000000), (1702743/1250000), (260467/125000)⟩],
    .empty⟩

theorem checked972 : row972.check Seed.band02.val.rho (Seed.band02.val.signs[5]'(by decide +kernel)) 6 := by decide +kernel

def row973 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3182149/5000000), (6720661/5000000), (20761871/10000000)⟩],
    .empty⟩

theorem checked973 : row973.check Seed.band02.val.rho (Seed.band02.val.signs[5]'(by decide +kernel)) 7 := by decide +kernel

def row974 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6361133/10000000), (13288147/10000000), (20704173/10000000)⟩],
    .empty⟩

theorem checked974 : row974.check Seed.band02.val.rho (Seed.band02.val.signs[5]'(by decide +kernel)) 8 := by decide +kernel

def row975 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6356601/10000000), (2627971/2000000), (10321321/5000000)⟩],
    .empty⟩

theorem checked975 : row975.check Seed.band02.val.rho (Seed.band02.val.signs[5]'(by decide +kernel)) 9 := by decide +kernel

def row976 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3162433/5000000), (518389/400000), (20548573/10000000)⟩],
    .empty⟩

theorem checked976 : row976.check Seed.band02.val.rho (Seed.band02.val.signs[5]'(by decide +kernel)) 10 := by decide +kernel

def row977 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6317613/10000000), (12812113/10000000), (1023981/500000)⟩],
    .empty⟩

theorem checked977 : row977.check Seed.band02.val.rho (Seed.band02.val.signs[5]'(by decide +kernel)) 11 := by decide +kernel

def row978 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1576953/2500000), (633243/500000), (10201547/5000000)⟩],
    .empty⟩

theorem checked978 : row978.check Seed.band02.val.rho (Seed.band02.val.signs[5]'(by decide +kernel)) 12 := by decide +kernel

def row979 : ProjectionRecord :=
  ⟨.defect,
    [⟨(248923/400000), (6247203/5000000), (20122397/10000000)⟩],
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

end Sharp.Seventeen.Projection
