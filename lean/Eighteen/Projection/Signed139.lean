module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1946 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5464161/10000000), (2014123/1250000), (18852171/10000000)⟩],
    .empty⟩

theorem checked1946 : row1946.check Seed.band04.val.rho (Seed.band04.val.signs[11]'(by decide +kernel)) 0 := by decide +kernel

def row1947 : ProjectionRecord :=
  ⟨.defect,
    [⟨(137571/250000), (3967523/2500000), (4726411/2500000)⟩],
    .empty⟩

theorem checked1947 : row1947.check Seed.band04.val.rho (Seed.band04.val.signs[11]'(by decide +kernel)) 1 := by decide +kernel

def row1948 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1107319/2000000), (3885823/2500000), (4734733/2500000)⟩],
    .empty⟩

theorem checked1948 : row1948.check Seed.band04.val.rho (Seed.band04.val.signs[11]'(by decide +kernel)) 2 := by decide +kernel

def row1949 : ProjectionRecord :=
  ⟨.defect,
    [⟨(43478/78125), (7607541/5000000), (18952491/10000000)⟩],
    .empty⟩

theorem checked1949 : row1949.check Seed.band04.val.rho (Seed.band04.val.signs[11]'(by decide +kernel)) 3 := by decide +kernel

def row1950 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1117681/2000000), (3721431/2500000), (2368349/1250000)⟩],
    .empty⟩

theorem checked1950 : row1950.check Seed.band04.val.rho (Seed.band04.val.signs[11]'(by decide +kernel)) 4 := by decide +kernel

def row1951 : ProjectionRecord :=
  ⟨.defect,
    [⟨(350381/625000), (363887/250000), (18922313/10000000)⟩],
    .empty⟩

theorem checked1951 : row1951.check Seed.band04.val.rho (Seed.band04.val.signs[11]'(by decide +kernel)) 5 := by decide +kernel

def row1952 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5598767/10000000), (14199619/10000000), (18857373/10000000)⟩],
    .empty⟩

theorem checked1952 : row1952.check Seed.band04.val.rho (Seed.band04.val.signs[11]'(by decide +kernel)) 6 := by decide +kernel

def row1953 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5605053/10000000), (13868373/10000000), (9398473/5000000)⟩],
    .empty⟩

theorem checked1953 : row1953.check Seed.band04.val.rho (Seed.band04.val.signs[11]'(by decide +kernel)) 7 := by decide +kernel

def row1954 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1401383/2500000), (1353703/1000000), (4679799/2500000)⟩],
    .empty⟩

theorem checked1954 : row1954.check Seed.band04.val.rho (Seed.band04.val.signs[11]'(by decide +kernel)) 8 := by decide +kernel

def row1955 : ProjectionRecord :=
  ⟨.defect,
    [⟨(558099/1000000), (2638343/2000000), (3720599/2000000)⟩],
    .empty⟩

theorem checked1955 : row1955.check Seed.band04.val.rho (Seed.band04.val.signs[11]'(by decide +kernel)) 9 := by decide +kernel

def row1956 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5539853/10000000), (12836433/10000000), (1845851/1000000)⟩],
    .empty⟩

theorem checked1956 : row1956.check Seed.band04.val.rho (Seed.band04.val.signs[11]'(by decide +kernel)) 10 := by decide +kernel

def row1957 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2761429/5000000), (625947/500000), (18331969/10000000)⟩],
    .empty⟩

theorem checked1957 : row1957.check Seed.band04.val.rho (Seed.band04.val.signs[11]'(by decide +kernel)) 11 := by decide +kernel

def row1958 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5481277/10000000), (2435691/2000000), (18168961/10000000)⟩],
    .empty⟩

theorem checked1958 : row1958.check Seed.band04.val.rho (Seed.band04.val.signs[11]'(by decide +kernel)) 12 := by decide +kernel

def row1959 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1071661/2000000), (5913341/5000000), (2221063/1250000)⟩],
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

end Sharp.Eighteen.Projection
