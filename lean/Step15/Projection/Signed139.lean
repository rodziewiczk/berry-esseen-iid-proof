module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1946 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7008631/10000000), (666167/400000), (9670641/5000000)⟩],
    .empty⟩

theorem checked1946 : row1946.check Seed.band04.val.rho (Seed.band04.val.signs[11]'(by decide +kernel)) 0 := by decide +kernel

def row1947 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3526861/5000000), (819951/500000), (302879/156250)⟩],
    .empty⟩

theorem checked1947 : row1947.check Seed.band04.val.rho (Seed.band04.val.signs[11]'(by decide +kernel)) 1 := by decide +kernel

def row1948 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7092837/10000000), (2007799/1250000), (9703749/5000000)⟩],
    .empty⟩

theorem checked1948 : row1948.check Seed.band04.val.rho (Seed.band04.val.signs[11]'(by decide +kernel)) 2 := by decide +kernel

def row1949 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3539859/5000000), (3135477/2000000), (4841993/2500000)⟩],
    .empty⟩

theorem checked1949 : row1949.check Seed.band04.val.rho (Seed.band04.val.signs[11]'(by decide +kernel)) 3 := by decide +kernel

def row1950 : ProjectionRecord :=
  ⟨.defect,
    [⟨(888261/1250000), (3067863/2000000), (1935349/1000000)⟩],
    .empty⟩

theorem checked1950 : row1950.check Seed.band04.val.rho (Seed.band04.val.signs[11]'(by decide +kernel)) 4 := by decide +kernel

def row1951 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7125783/10000000), (120007/80000), (9660327/5000000)⟩],
    .empty⟩

theorem checked1951 : row1951.check Seed.band04.val.rho (Seed.band04.val.signs[11]'(by decide +kernel)) 5 := by decide +kernel

def row1952 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7138659/10000000), (458197/312500), (4817487/2500000)⟩],
    .empty⟩

theorem checked1952 : row1952.check Seed.band04.val.rho (Seed.band04.val.signs[11]'(by decide +kernel)) 6 := by decide +kernel

def row1953 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7115987/10000000), (7147049/5000000), (9587741/5000000)⟩],
    .empty⟩

theorem checked1953 : row1953.check Seed.band04.val.rho (Seed.band04.val.signs[11]'(by decide +kernel)) 7 := by decide +kernel

def row1954 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3557477/5000000), (6977983/5000000), (4772663/2500000)⟩],
    .empty⟩

theorem checked1954 : row1954.check Seed.band04.val.rho (Seed.band04.val.signs[11]'(by decide +kernel)) 8 := by decide +kernel

def row1955 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1769639/2500000), (2717769/2000000), (18963503/10000000)⟩],
    .empty⟩

theorem checked1955 : row1955.check Seed.band04.val.rho (Seed.band04.val.signs[11]'(by decide +kernel)) 9 := by decide +kernel

def row1956 : ProjectionRecord :=
  ⟨.defect,
    [⟨(14127/20000), (2651959/2000000), (9423217/5000000)⟩,
     ⟨(892707/2000000), (486257/625000), (10973487/10000000)⟩],
    .empty⟩

theorem checked1956 : row1956.check Seed.band04.val.rho (Seed.band04.val.signs[11]'(by decide +kernel)) 10 := by decide +kernel

def row1957 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6997679/10000000), (12892747/10000000), (9337061/5000000)⟩,
     ⟨(138389/312500), (7571563/10000000), (5430119/5000000)⟩],
    .empty⟩

theorem checked1957 : row1957.check Seed.band04.val.rho (Seed.band04.val.signs[11]'(by decide +kernel)) 11 := by decide +kernel

def row1958 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(6940949/10000000), (12542659/10000000), (18501497/10000000)⟩],
    .empty⟩

theorem checked1958 : row1958.check Seed.band04.val.rho (Seed.band04.val.signs[11]'(by decide +kernel)) 12 := by decide +kernel

def row1959 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(6785187/10000000), (6089673/5000000), (4524037/2500000)⟩],
    .empty⟩

theorem checked1959 : row1959.check Seed.band04.val.rho (Seed.band04.val.signs[11]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed139 : SignedCertificate Seed.band04.val.rho
    (Seed.band04.val.signs[11]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row1946, checked1946⟩
  | ⟨1, _⟩ => ⟨row1947, checked1947⟩
  | ⟨2, _⟩ => ⟨row1948, checked1948⟩
  | ⟨3, _⟩ => ⟨row1949, checked1949⟩
  | ⟨4, _⟩ => ⟨row1950, checked1950⟩
  | ⟨5, _⟩ => ⟨row1951, checked1951⟩
  | ⟨6, _⟩ => ⟨row1952, checked1952⟩
  | ⟨7, _⟩ => ⟨row1953, checked1953⟩
  | ⟨8, _⟩ => ⟨row1954, checked1954⟩
  | ⟨9, _⟩ => ⟨row1955, checked1955⟩
  | ⟨10, _⟩ => ⟨row1956, checked1956⟩
  | ⟨11, _⟩ => ⟨row1957, checked1957⟩
  | ⟨12, _⟩ => ⟨row1958, checked1958⟩
  | ⟨13, _⟩ => ⟨row1959, checked1959⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step15.Projection
