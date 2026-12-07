module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2044 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4908831/10000000), (16442151/10000000), (12803029/10000000)⟩],
    .empty⟩

theorem checked2044 : row2044.check Seed.band04.val.rho (Seed.band04.val.signs[18]'(by decide +kernel)) 0 := by decide +kernel

def row2045 : ProjectionRecord :=
  ⟨.defect,
    [⟨(491289/1000000), (4085753/2500000), (13005913/10000000)⟩],
    .empty⟩

theorem checked2045 : row2045.check Seed.band04.val.rho (Seed.band04.val.signs[18]'(by decide +kernel)) 1 := by decide +kernel

def row2046 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4875797/10000000), (8038481/5000000), (13215367/10000000)⟩],
    .empty⟩

theorem checked2046 : row2046.check Seed.band04.val.rho (Seed.band04.val.signs[18]'(by decide +kernel)) 2 := by decide +kernel

def row2047 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2407269/5000000), (7893061/5000000), (836039/625000)⟩],
    .empty⟩

theorem checked2047 : row2047.check Seed.band04.val.rho (Seed.band04.val.signs[18]'(by decide +kernel)) 3 := by decide +kernel

def row2048 : ProjectionRecord :=
  ⟨.defect,
    [⟨(963007/2000000), (7827553/5000000), (3418139/2500000)⟩],
    .empty⟩

theorem checked2048 : row2048.check Seed.band04.val.rho (Seed.band04.val.signs[18]'(by decide +kernel)) 4 := by decide +kernel

def row2049 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2397303/5000000), (15528169/10000000), (3490143/2500000)⟩],
    .empty⟩

theorem checked2049 : row2049.check Seed.band04.val.rho (Seed.band04.val.signs[18]'(by decide +kernel)) 5 := by decide +kernel

def row2050 : ProjectionRecord :=
  ⟨.defect,
    [⟨(958699/2000000), (3083277/2000000), (14260227/10000000)⟩],
    .empty⟩

theorem checked2050 : row2050.check Seed.band04.val.rho (Seed.band04.val.signs[18]'(by decide +kernel)) 6 := by decide +kernel

def row2051 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4768267/10000000), (1526961/1000000), (3629647/2500000)⟩],
    .empty⟩

theorem checked2051 : row2051.check Seed.band04.val.rho (Seed.band04.val.signs[18]'(by decide +kernel)) 7 := by decide +kernel

def row2052 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1185241/2500000), (15113223/10000000), (7380777/5000000)⟩,
     ⟨(3048453/10000000), (8002637/10000000), (877307/1000000)⟩],
    .empty⟩

theorem checked2052 : row2052.check Seed.band04.val.rho (Seed.band04.val.signs[18]'(by decide +kernel)) 8 := by decide +kernel

def row2053 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2355909/5000000), (3736867/2500000), (14988729/10000000)⟩,
     ⟨(3084949/10000000), (7856211/10000000), (4420103/5000000)⟩],
    .empty⟩

theorem checked2053 : row2053.check Seed.band04.val.rho (Seed.band04.val.signs[18]'(by decide +kernel)) 9 := by decide +kernel

def row2054 : ProjectionRecord :=
  ⟨.defect,
    [⟨(477993/1000000), (115411/78125), (7599881/5000000)⟩,
     ⟨(124473/400000), (3860799/5000000), (8862963/10000000)⟩],
    .empty⟩

theorem checked2054 : row2054.check Seed.band04.val.rho (Seed.band04.val.signs[18]'(by decide +kernel)) 10 := by decide +kernel

def row2055 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4845097/10000000), (364723/250000), (15394349/10000000)⟩,
     ⟨(1568251/5000000), (1516907/2000000), (8875741/10000000)⟩],
    .empty⟩

theorem checked2055 : row2055.check Seed.band04.val.rho (Seed.band04.val.signs[18]'(by decide +kernel)) 11 := by decide +kernel

def row2056 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4906413/10000000), (2879341/2000000), (622889/400000)⟩,
     ⟨(19743/62500), (3722729/5000000), (2219559/2500000)⟩],
    .empty⟩

theorem checked2056 : row2056.check Seed.band04.val.rho (Seed.band04.val.signs[18]'(by decide +kernel)) 12 := by decide +kernel

def row2057 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(987361/2000000), (354907/250000), (7818179/5000000)⟩,
     ⟨(789739/2500000), (1825347/2500000), (4384747/5000000)⟩],
    .empty⟩

theorem checked2057 : row2057.check Seed.band04.val.rho (Seed.band04.val.signs[18]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed146 : SignedCertificate Seed.band04.val.rho
    (Seed.band04.val.signs[18]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row2044, checked2044⟩
  | ⟨1, _⟩ => ⟨row2045, checked2045⟩
  | ⟨2, _⟩ => ⟨row2046, checked2046⟩
  | ⟨3, _⟩ => ⟨row2047, checked2047⟩
  | ⟨4, _⟩ => ⟨row2048, checked2048⟩
  | ⟨5, _⟩ => ⟨row2049, checked2049⟩
  | ⟨6, _⟩ => ⟨row2050, checked2050⟩
  | ⟨7, _⟩ => ⟨row2051, checked2051⟩
  | ⟨8, _⟩ => ⟨row2052, checked2052⟩
  | ⟨9, _⟩ => ⟨row2053, checked2053⟩
  | ⟨10, _⟩ => ⟨row2054, checked2054⟩
  | ⟨11, _⟩ => ⟨row2055, checked2055⟩
  | ⟨12, _⟩ => ⟨row2056, checked2056⟩
  | ⟨13, _⟩ => ⟨row2057, checked2057⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Seventeen.Projection
