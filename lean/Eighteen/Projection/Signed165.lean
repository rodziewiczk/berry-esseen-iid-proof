module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2310 : ProjectionRecord :=
  ⟨.defect,
    [⟨(396249/400000), (27103/16000), (28279463/10000000)⟩],
    .empty⟩

theorem checked2310 : row2310.check Seed.band05.val.rho (Seed.band05.val.signs[5]'(by decide +kernel)) 0 := by decide +kernel

def row2311 : ProjectionRecord :=
  ⟨.defect,
    [⟨(79269/80000), (16716581/10000000), (1406381/500000)⟩],
    .empty⟩

theorem checked2311 : row2311.check Seed.band05.val.rho (Seed.band05.val.signs[5]'(by decide +kernel)) 1 := by decide +kernel

def row2312 : ProjectionRecord :=
  ⟨.defect,
    [⟨(987/1000), (16399863/10000000), (6982739/2500000)⟩],
    .empty⟩

theorem checked2312 : row2312.check Seed.band05.val.rho (Seed.band05.val.signs[5]'(by decide +kernel)) 2 := by decide +kernel

def row2313 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9860481/10000000), (16123007/10000000), (3469359/1250000)⟩],
    .empty⟩

theorem checked2313 : row2313.check Seed.band05.val.rho (Seed.band05.val.signs[5]'(by decide +kernel)) 3 := by decide +kernel

def row2314 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2456207/2500000), (3955999/2500000), (3443571/1250000)⟩],
    .empty⟩

theorem checked2314 : row2314.check Seed.band05.val.rho (Seed.band05.val.signs[5]'(by decide +kernel)) 4 := by decide +kernel

def row2315 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9783567/10000000), (15525933/10000000), (6832833/2500000)⟩],
    .empty⟩

theorem checked2315 : row2315.check Seed.band05.val.rho (Seed.band05.val.signs[5]'(by decide +kernel)) 5 := by decide +kernel

def row2316 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1944687/2000000), (608621/400000), (27091321/10000000)⟩],
    .empty⟩

theorem checked2316 : row2316.check Seed.band05.val.rho (Seed.band05.val.signs[5]'(by decide +kernel)) 6 := by decide +kernel

def row2317 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9690959/10000000), (14952267/10000000), (21497/8000)⟩],
    .empty⟩

theorem checked2317 : row2317.check Seed.band05.val.rho (Seed.band05.val.signs[5]'(by decide +kernel)) 7 := by decide +kernel

def row2318 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9633277/10000000), (7334351/5000000), (3327889/1250000)⟩],
    .empty⟩

theorem checked2318 : row2318.check Seed.band05.val.rho (Seed.band05.val.signs[5]'(by decide +kernel)) 8 := by decide +kernel

def row2319 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9558281/10000000), (7186673/5000000), (26354397/10000000)⟩],
    .empty⟩

theorem checked2319 : row2319.check Seed.band05.val.rho (Seed.band05.val.signs[5]'(by decide +kernel)) 9 := by decide +kernel

def row2320 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1898073/2000000), (7046091/5000000), (521749/200000)⟩],
    .empty⟩

theorem checked2320 : row2320.check Seed.band05.val.rho (Seed.band05.val.signs[5]'(by decide +kernel)) 10 := by decide +kernel

def row2321 : ProjectionRecord :=
  ⟨.defect,
    [⟨(470877/500000), (6906193/5000000), (6452891/2500000)⟩],
    .empty⟩

theorem checked2321 : row2321.check Seed.band05.val.rho (Seed.band05.val.signs[5]'(by decide +kernel)) 11 := by decide +kernel

def row2322 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9313909/10000000), (13522489/10000000), (25478839/10000000)⟩],
    .empty⟩

theorem checked2322 : row2322.check Seed.band05.val.rho (Seed.band05.val.signs[5]'(by decide +kernel)) 12 := by decide +kernel

def row2323 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1816869/2000000), (827863/625000), (62019/25000)⟩],
    .empty⟩

theorem checked2323 : row2323.check Seed.band05.val.rho (Seed.band05.val.signs[5]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed165 : SignedCertificate Seed.band05.val.rho
    (Seed.band05.val.signs[5]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row2310, checked2310⟩
  | ⟨1, _⟩ => ⟨row2311, checked2311⟩
  | ⟨2, _⟩ => ⟨row2312, checked2312⟩
  | ⟨3, _⟩ => ⟨row2313, checked2313⟩
  | ⟨4, _⟩ => ⟨row2314, checked2314⟩
  | ⟨5, _⟩ => ⟨row2315, checked2315⟩
  | ⟨6, _⟩ => ⟨row2316, checked2316⟩
  | ⟨7, _⟩ => ⟨row2317, checked2317⟩
  | ⟨8, _⟩ => ⟨row2318, checked2318⟩
  | ⟨9, _⟩ => ⟨row2319, checked2319⟩
  | ⟨10, _⟩ => ⟨row2320, checked2320⟩
  | ⟨11, _⟩ => ⟨row2321, checked2321⟩
  | ⟨12, _⟩ => ⟨row2322, checked2322⟩
  | ⟨13, _⟩ => ⟨row2323, checked2323⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Eighteen.Projection
