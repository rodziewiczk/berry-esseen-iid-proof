module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1960 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5392033/10000000), (16175979/10000000), (17832083/10000000)⟩],
    .empty⟩

theorem checked1960 : row1960.check Seed.band04.val.rho (Seed.band04.val.signs[12]'(by decide +kernel)) 0 := by decide +kernel

def row1961 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5432567/10000000), (15936397/10000000), (1790109/1000000)⟩],
    .empty⟩

theorem checked1961 : row1961.check Seed.band04.val.rho (Seed.band04.val.signs[12]'(by decide +kernel)) 1 := by decide +kernel

def row1962 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5468063/10000000), (77991/50000), (17948909/10000000)⟩],
    .empty⟩

theorem checked1962 : row1962.check Seed.band04.val.rho (Seed.band04.val.signs[12]'(by decide +kernel)) 2 := by decide +kernel

def row1963 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5498213/10000000), (3051709/2000000), (17975979/10000000)⟩],
    .empty⟩

theorem checked1963 : row1963.check Seed.band04.val.rho (Seed.band04.val.signs[12]'(by decide +kernel)) 3 := by decide +kernel

def row1964 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5522759/10000000), (7458849/5000000), (8991381/5000000)⟩],
    .empty⟩

theorem checked1964 : row1964.check Seed.band04.val.rho (Seed.band04.val.signs[12]'(by decide +kernel)) 4 := by decide +kernel

def row1965 : ProjectionRecord :=
  ⟨.defect,
    [⟨(346343/625000), (7287963/5000000), (8984869/5000000)⟩],
    .empty⟩

theorem checked1965 : row1965.check Seed.band04.val.rho (Seed.band04.val.signs[12]'(by decide +kernel)) 5 := by decide +kernel

def row1966 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1110847/2000000), (14233497/10000000), (4484349/2500000)⟩],
    .empty⟩

theorem checked1966 : row1966.check Seed.band04.val.rho (Seed.band04.val.signs[12]'(by decide +kernel)) 6 := by decide +kernel

def row1967 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5539053/10000000), (216623/156250), (1786219/1000000)⟩],
    .empty⟩

theorem checked1967 : row1967.check Seed.band04.val.rho (Seed.band04.val.signs[12]'(by decide +kernel)) 7 := by decide +kernel

def row1968 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5539499/10000000), (2704179/2000000), (17792867/10000000)⟩],
    .empty⟩

theorem checked1968 : row1968.check Seed.band04.val.rho (Seed.band04.val.signs[12]'(by decide +kernel)) 8 := by decide +kernel

def row1969 : ProjectionRecord :=
  ⟨.defect,
    [⟨(689011/1250000), (13154569/10000000), (17682119/10000000)⟩],
    .empty⟩

theorem checked1969 : row1969.check Seed.band04.val.rho (Seed.band04.val.signs[12]'(by decide +kernel)) 9 := by decide +kernel

def row1970 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5500041/10000000), (12825583/10000000), (17577787/10000000)⟩],
    .empty⟩

theorem checked1970 : row1970.check Seed.band04.val.rho (Seed.band04.val.signs[12]'(by decide +kernel)) 10 := by decide +kernel

def row1971 : ProjectionRecord :=
  ⟨.defect,
    [⟨(68101/125000), (2491349/2000000), (696803/400000)⟩],
    .empty⟩

theorem checked1971 : row1971.check Seed.band04.val.rho (Seed.band04.val.signs[12]'(by decide +kernel)) 11 := by decide +kernel

def row1972 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5410067/10000000), (6058859/5000000), (269817/156250)⟩],
    .empty⟩

theorem checked1972 : row1972.check Seed.band04.val.rho (Seed.band04.val.signs[12]'(by decide +kernel)) 12 := by decide +kernel

def row1973 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2686431/5000000), (2975851/2500000), (17080693/10000000)⟩],
    .empty⟩

theorem checked1973 : row1973.check Seed.band04.val.rho (Seed.band04.val.signs[12]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed140 : SignedCertificate Seed.band04.val.rho
    (Seed.band04.val.signs[12]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row1960, checked1960⟩
  | ⟨1, _⟩ => ⟨row1961, checked1961⟩
  | ⟨2, _⟩ => ⟨row1962, checked1962⟩
  | ⟨3, _⟩ => ⟨row1963, checked1963⟩
  | ⟨4, _⟩ => ⟨row1964, checked1964⟩
  | ⟨5, _⟩ => ⟨row1965, checked1965⟩
  | ⟨6, _⟩ => ⟨row1966, checked1966⟩
  | ⟨7, _⟩ => ⟨row1967, checked1967⟩
  | ⟨8, _⟩ => ⟨row1968, checked1968⟩
  | ⟨9, _⟩ => ⟨row1969, checked1969⟩
  | ⟨10, _⟩ => ⟨row1970, checked1970⟩
  | ⟨11, _⟩ => ⟨row1971, checked1971⟩
  | ⟨12, _⟩ => ⟨row1972, checked1972⟩
  | ⟨13, _⟩ => ⟨row1973, checked1973⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Seventeen.Projection
