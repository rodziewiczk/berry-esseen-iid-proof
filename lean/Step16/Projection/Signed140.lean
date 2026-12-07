module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1960 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2923779/5000000), (16313671/10000000), (8984297/5000000)⟩],
    .empty⟩

theorem checked1960 : row1960.check Seed.band04.val.rho (Seed.band04.val.signs[12]'(by decide +kernel)) 0 := by decide +kernel

def row1961 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5893437/10000000), (16068663/10000000), (9022623/5000000)⟩],
    .empty⟩

theorem checked1961 : row1961.check Seed.band04.val.rho (Seed.band04.val.signs[12]'(by decide +kernel)) 1 := by decide +kernel

def row1962 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1483559/2500000), (491577/312500), (1810127/1000000)⟩],
    .empty⟩

theorem checked1962 : row1962.check Seed.band04.val.rho (Seed.band04.val.signs[12]'(by decide +kernel)) 2 := by decide +kernel

def row1963 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2984807/5000000), (3078167/2000000), (18137079/10000000)⟩],
    .empty⟩

theorem checked1963 : row1963.check Seed.band04.val.rho (Seed.band04.val.signs[12]'(by decide +kernel)) 3 := by decide +kernel

def row1964 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5999281/10000000), (7525021/5000000), (18153109/10000000)⟩],
    .empty⟩

theorem checked1964 : row1964.check Seed.band04.val.rho (Seed.band04.val.signs[12]'(by decide +kernel)) 4 := by decide +kernel

def row1965 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6022997/10000000), (14708349/10000000), (9074907/5000000)⟩],
    .empty⟩

theorem checked1965 : row1965.check Seed.band04.val.rho (Seed.band04.val.signs[12]'(by decide +kernel)) 5 := by decide +kernel

def row1966 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1510141/2500000), (7183011/5000000), (18127661/10000000)⟩],
    .empty⟩

theorem checked1966 : row1966.check Seed.band04.val.rho (Seed.band04.val.signs[12]'(by decide +kernel)) 6 := by decide +kernel

def row1967 : ProjectionRecord :=
  ⟨.defect,
    [⟨(753373/1250000), (13994941/10000000), (18061661/10000000)⟩],
    .empty⟩

theorem checked1967 : row1967.check Seed.band04.val.rho (Seed.band04.val.signs[12]'(by decide +kernel)) 7 := by decide +kernel

def row1968 : ProjectionRecord :=
  ⟨.defect,
    [⟨(37699/62500), (13652109/10000000), (3600677/2000000)⟩],
    .empty⟩

theorem checked1968 : row1968.check Seed.band04.val.rho (Seed.band04.val.signs[12]'(by decide +kernel)) 8 := by decide +kernel

def row1969 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1507553/2500000), (13309453/10000000), (8963839/5000000)⟩],
    .empty⟩

theorem checked1969 : row1969.check Seed.band04.val.rho (Seed.band04.val.signs[12]'(by decide +kernel)) 9 := by decide +kernel

def row1970 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5997451/10000000), (6475187/5000000), (17810177/10000000)⟩],
    .empty⟩

theorem checked1970 : row1970.check Seed.band04.val.rho (Seed.band04.val.signs[12]'(by decide +kernel)) 10 := by decide +kernel

def row1971 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5982781/10000000), (3155483/2500000), (8850591/5000000)⟩],
    .empty⟩

theorem checked1971 : row1971.check Seed.band04.val.rho (Seed.band04.val.signs[12]'(by decide +kernel)) 11 := by decide +kernel

def row1972 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(296579/500000), (12265963/10000000), (17546277/10000000)⟩],
    .empty⟩

theorem checked1972 : row1972.check Seed.band04.val.rho (Seed.band04.val.signs[12]'(by decide +kernel)) 12 := by decide +kernel

def row1973 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(2936933/5000000), (12024949/10000000), (17353239/10000000)⟩],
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

end Sharp.Step16.Projection
