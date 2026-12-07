module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1960 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5007383/10000000), (16065549/10000000), (1772571/1000000)⟩],
    .empty⟩

theorem checked1960 : row1960.check Seed.band04.val.rho (Seed.band04.val.signs[12]'(by decide +kernel)) 0 := by decide +kernel

def row1961 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1261407/2500000), (15826343/10000000), (556121/312500)⟩],
    .empty⟩

theorem checked1961 : row1961.check Seed.band04.val.rho (Seed.band04.val.signs[12]'(by decide +kernel)) 1 := by decide +kernel

def row1962 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5079119/10000000), (15488281/10000000), (17844787/10000000)⟩],
    .empty⟩

theorem checked1962 : row1962.check Seed.band04.val.rho (Seed.band04.val.signs[12]'(by decide +kernel)) 2 := by decide +kernel

def row1963 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1021513/2000000), (946797/625000), (139632/78125)⟩],
    .empty⟩

theorem checked1963 : row1963.check Seed.band04.val.rho (Seed.band04.val.signs[12]'(by decide +kernel)) 3 := by decide +kernel

def row1964 : ProjectionRecord :=
  ⟨.defect,
    [⟨(205229/400000), (7404011/5000000), (17880661/10000000)⟩],
    .empty⟩

theorem checked1964 : row1964.check Seed.band04.val.rho (Seed.band04.val.signs[12]'(by decide +kernel)) 4 := by decide +kernel

def row1965 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2574199/5000000), (14466363/10000000), (8934281/5000000)⟩],
    .empty⟩

theorem checked1965 : row1965.check Seed.band04.val.rho (Seed.band04.val.signs[12]'(by decide +kernel)) 5 := by decide +kernel

def row1966 : ProjectionRecord :=
  ⟨.defect,
    [⟨(516043/1000000), (14124043/10000000), (17837091/10000000)⟩],
    .empty⟩

theorem checked1966 : row1966.check Seed.band04.val.rho (Seed.band04.val.signs[12]'(by decide +kernel)) 6 := by decide +kernel

def row1967 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2573669/5000000), (13755891/10000000), (17763969/10000000)⟩],
    .empty⟩

theorem checked1967 : row1967.check Seed.band04.val.rho (Seed.band04.val.signs[12]'(by decide +kernel)) 7 := by decide +kernel

def row1968 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5147773/10000000), (6706511/5000000), (88477/50000)⟩],
    .empty⟩

theorem checked1968 : row1968.check Seed.band04.val.rho (Seed.band04.val.signs[12]'(by decide +kernel)) 8 := by decide +kernel

def row1969 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5123137/10000000), (13052437/10000000), (8793299/5000000)⟩],
    .empty⟩

theorem checked1969 : row1969.check Seed.band04.val.rho (Seed.band04.val.signs[12]'(by decide +kernel)) 9 := by decide +kernel

def row1970 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1277949/2500000), (3180899/2500000), (17482911/10000000)⟩],
    .empty⟩

theorem checked1970 : row1970.check Seed.band04.val.rho (Seed.band04.val.signs[12]'(by decide +kernel)) 10 := by decide +kernel

def row1971 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1012927/2000000), (123569/100000), (3465533/2000000)⟩],
    .empty⟩

theorem checked1971 : row1971.check Seed.band04.val.rho (Seed.band04.val.signs[12]'(by decide +kernel)) 11 := by decide +kernel

def row1972 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5029953/10000000), (1502421/1250000), (8588819/5000000)⟩],
    .empty⟩

theorem checked1972 : row1972.check Seed.band04.val.rho (Seed.band04.val.signs[12]'(by decide +kernel)) 12 := by decide +kernel

def row1973 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4994779/10000000), (11805051/10000000), (2123733/1250000)⟩],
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

end Sharp.Eighteen.Projection
