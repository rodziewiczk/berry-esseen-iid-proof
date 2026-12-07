module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1960 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3194279/5000000), (3294729/2000000), (9061413/5000000)⟩],
    .empty⟩

theorem checked1960 : row1960.check Seed.band04.val.rho (Seed.band04.val.signs[12]'(by decide +kernel)) 0 := by decide +kernel

def row1961 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6437559/10000000), (8114057/5000000), (1137363/625000)⟩],
    .empty⟩

theorem checked1961 : row1961.check Seed.band04.val.rho (Seed.band04.val.signs[12]'(by decide +kernel)) 1 := by decide +kernel

def row1962 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6481137/10000000), (7944859/5000000), (18252243/10000000)⟩],
    .empty⟩

theorem checked1962 : row1962.check Seed.band04.val.rho (Seed.band04.val.signs[12]'(by decide +kernel)) 2 := by decide +kernel

def row1963 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6518927/10000000), (15549907/10000000), (3657309/2000000)⟩],
    .empty⟩

theorem checked1963 : row1963.check Seed.band04.val.rho (Seed.band04.val.signs[12]'(by decide +kernel)) 3 := by decide +kernel

def row1964 : ProjectionRecord :=
  ⟨.defect,
    [⟨(818827/1250000), (950559/625000), (4575287/2500000)⟩],
    .empty⟩

theorem checked1964 : row1964.check Seed.band04.val.rho (Seed.band04.val.signs[12]'(by decide +kernel)) 4 := by decide +kernel

def row1965 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3287973/5000000), (1486709/1000000), (9148253/5000000)⟩],
    .empty⟩

theorem checked1965 : row1965.check Seed.band04.val.rho (Seed.band04.val.signs[12]'(by decide +kernel)) 5 := by decide +kernel

def row1966 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3297353/5000000), (1452461/1000000), (4568271/2500000)⟩],
    .empty⟩

theorem checked1966 : row1966.check Seed.band04.val.rho (Seed.band04.val.signs[12]'(by decide +kernel)) 6 := by decide +kernel

def row1967 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3289053/5000000), (707577/500000), (4551043/2500000)⟩],
    .empty⟩

theorem checked1967 : row1967.check Seed.band04.val.rho (Seed.band04.val.signs[12]'(by decide +kernel)) 7 := by decide +kernel

def row1968 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6583277/10000000), (13808561/10000000), (18144791/10000000)⟩],
    .empty⟩

theorem checked1968 : row1968.check Seed.band04.val.rho (Seed.band04.val.signs[12]'(by decide +kernel)) 8 := by decide +kernel

def row1969 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3290757/5000000), (2693151/2000000), (18068053/10000000)⟩],
    .empty⟩

theorem checked1969 : row1969.check Seed.band04.val.rho (Seed.band04.val.signs[12]'(by decide +kernel)) 9 := by decide +kernel

def row1970 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6544429/10000000), (13098623/10000000), (3589583/2000000)⟩,
     ⟨(4031311/10000000), (1868809/2500000), (10329961/10000000)⟩],
    .empty⟩

theorem checked1970 : row1970.check Seed.band04.val.rho (Seed.band04.val.signs[12]'(by decide +kernel)) 10 := by decide +kernel

def row1971 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6528717/10000000), (1596247/1250000), (8919021/5000000)⟩,
     ⟨(3999569/10000000), (908301/1250000), (5118043/5000000)⟩],
    .empty⟩

theorem checked1971 : row1971.check Seed.band04.val.rho (Seed.band04.val.signs[12]'(by decide +kernel)) 11 := by decide +kernel

def row1972 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(6471059/10000000), (12411203/10000000), (3535983/2000000)⟩],
    .empty⟩

theorem checked1972 : row1972.check Seed.band04.val.rho (Seed.band04.val.signs[12]'(by decide +kernel)) 12 := by decide +kernel

def row1973 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(40047/62500), (3042111/2500000), (2185677/1250000)⟩],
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

end Sharp.Step15.Projection
