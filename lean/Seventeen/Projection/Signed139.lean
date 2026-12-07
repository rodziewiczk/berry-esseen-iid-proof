module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1946 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2967/5000), (8179977/5000000), (19063161/10000000)⟩],
    .empty⟩

theorem checked1946 : row1946.check Seed.band04.val.rho (Seed.band04.val.signs[11]'(by decide +kernel)) 0 := by decide +kernel

def row1947 : ProjectionRecord :=
  ⟨.defect,
    [⟨(119473/200000), (8052893/5000000), (9554481/5000000)⟩],
    .empty⟩

theorem checked1947 : row1947.check Seed.band04.val.rho (Seed.band04.val.signs[11]'(by decide +kernel)) 1 := by decide +kernel

def row1948 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3004019/5000000), (15769673/10000000), (1913489/1000000)⟩],
    .empty⟩

theorem checked1948 : row1948.check Seed.band04.val.rho (Seed.band04.val.signs[11]'(by decide +kernel)) 2 := by decide +kernel

def row1949 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6001377/10000000), (480939/312500), (9551263/5000000)⟩],
    .empty⟩

theorem checked1949 : row1949.check Seed.band04.val.rho (Seed.band04.val.signs[11]'(by decide +kernel)) 3 := by decide +kernel

def row1950 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1506137/2500000), (7526227/5000000), (954521/500000)⟩],
    .empty⟩

theorem checked1950 : row1950.check Seed.band04.val.rho (Seed.band04.val.signs[11]'(by decide +kernel)) 4 := by decide +kernel

def row1951 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6041849/10000000), (2942897/2000000), (19059827/10000000)⟩],
    .empty⟩

theorem checked1951 : row1951.check Seed.band04.val.rho (Seed.band04.val.signs[11]'(by decide +kernel)) 5 := by decide +kernel

def row1952 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1513289/2500000), (14376383/10000000), (3802247/2000000)⟩],
    .empty⟩

theorem checked1952 : row1952.check Seed.band04.val.rho (Seed.band04.val.signs[11]'(by decide +kernel)) 6 := by decide +kernel

def row1953 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6036559/10000000), (14012053/10000000), (4730473/2500000)⟩],
    .empty⟩

theorem checked1953 : row1953.check Seed.band04.val.rho (Seed.band04.val.signs[11]'(by decide +kernel)) 7 := by decide +kernel

def row1954 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3017823/5000000), (13674401/10000000), (3767781/2000000)⟩],
    .empty⟩

theorem checked1954 : row1954.check Seed.band04.val.rho (Seed.band04.val.signs[11]'(by decide +kernel)) 8 := by decide +kernel

def row1955 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1201391/2000000), (332917/250000), (4679139/2500000)⟩],
    .empty⟩

theorem checked1955 : row1955.check Seed.band04.val.rho (Seed.band04.val.signs[11]'(by decide +kernel)) 9 := by decide +kernel

def row1956 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5993731/10000000), (6496783/5000000), (4650269/2500000)⟩],
    .empty⟩

theorem checked1956 : row1956.check Seed.band04.val.rho (Seed.band04.val.signs[11]'(by decide +kernel)) 10 := by decide +kernel

def row1957 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2970353/5000000), (12631823/10000000), (4608667/2500000)⟩],
    .empty⟩

theorem checked1957 : row1957.check Seed.band04.val.rho (Seed.band04.val.signs[11]'(by decide +kernel)) 11 := by decide +kernel

def row1958 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5894097/10000000), (2457111/2000000), (18266381/10000000)⟩],
    .empty⟩

theorem checked1958 : row1958.check Seed.band04.val.rho (Seed.band04.val.signs[11]'(by decide +kernel)) 12 := by decide +kernel

def row1959 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1152411/2000000), (11927647/10000000), (111659/62500)⟩],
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

end Sharp.Seventeen.Projection
