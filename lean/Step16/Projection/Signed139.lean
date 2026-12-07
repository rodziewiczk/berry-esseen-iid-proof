module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1946 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3212273/5000000), (8246629/5000000), (3837823/2000000)⟩],
    .empty⟩

theorem checked1946 : row1946.check Seed.band04.val.rho (Seed.band04.val.signs[11]'(by decide +kernel)) 0 := by decide +kernel

def row1947 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6466741/10000000), (8119321/5000000), (19233629/10000000)⟩],
    .empty⟩

theorem checked1947 : row1947.check Seed.band04.val.rho (Seed.band04.val.signs[11]'(by decide +kernel)) 1 := by decide +kernel

def row1948 : ProjectionRecord :=
  ⟨.defect,
    [⟨(325167/500000), (15902297/10000000), (9629167/5000000)⟩],
    .empty⟩

theorem checked1948 : row1948.check Seed.band04.val.rho (Seed.band04.val.signs[11]'(by decide +kernel)) 2 := by decide +kernel

def row1949 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3246927/5000000), (3880039/2500000), (19222651/10000000)⟩],
    .empty⟩

theorem checked1949 : row1949.check Seed.band04.val.rho (Seed.band04.val.signs[11]'(by decide +kernel)) 3 := by decide +kernel

def row1950 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6518521/10000000), (7591173/5000000), (9604731/5000000)⟩],
    .empty⟩

theorem checked1950 : row1950.check Seed.band04.val.rho (Seed.band04.val.signs[11]'(by decide +kernel)) 4 := by decide +kernel

def row1951 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6536941/10000000), (3711041/2500000), (2397231/1250000)⟩],
    .empty⟩

theorem checked1951 : row1951.check Seed.band04.val.rho (Seed.band04.val.signs[11]'(by decide +kernel)) 5 := by decide +kernel

def row1952 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6548981/10000000), (14505849/10000000), (19128293/10000000)⟩],
    .empty⟩

theorem checked1952 : row1952.check Seed.band04.val.rho (Seed.band04.val.signs[11]'(by decide +kernel)) 6 := by decide +kernel

def row1953 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3264849/5000000), (1413973/1000000), (19036597/10000000)⟩],
    .empty⟩

theorem checked1953 : row1953.check Seed.band04.val.rho (Seed.band04.val.signs[11]'(by decide +kernel)) 7 := by decide +kernel

def row1954 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6528729/10000000), (6900929/5000000), (1895277/1000000)⟩],
    .empty⟩

theorem checked1954 : row1954.check Seed.band04.val.rho (Seed.band04.val.signs[11]'(by decide +kernel)) 8 := by decide +kernel

def row1955 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1624147/2500000), (209959/156250), (18828217/10000000)⟩],
    .empty⟩

theorem checked1955 : row1955.check Seed.band04.val.rho (Seed.band04.val.signs[11]'(by decide +kernel)) 9 := by decide +kernel

def row1956 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6482507/10000000), (6557003/5000000), (4678003/2500000)⟩],
    .empty⟩

theorem checked1956 : row1956.check Seed.band04.val.rho (Seed.band04.val.signs[11]'(by decide +kernel)) 10 := by decide +kernel

def row1957 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1605923/2500000), (12749779/10000000), (18542859/10000000)⟩],
    .empty⟩

theorem checked1957 : row1957.check Seed.band04.val.rho (Seed.band04.val.signs[11]'(by decide +kernel)) 11 := by decide +kernel

def row1958 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3186251/5000000), (3100437/2500000), (18372579/10000000)⟩],
    .empty⟩

theorem checked1958 : row1958.check Seed.band04.val.rho (Seed.band04.val.signs[11]'(by decide +kernel)) 12 := by decide +kernel

def row1959 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(6229563/10000000), (1204131/1000000), (8984787/5000000)⟩],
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

end Sharp.Step16.Projection
