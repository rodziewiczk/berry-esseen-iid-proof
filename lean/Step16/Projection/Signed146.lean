module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2044 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5323533/10000000), (2069869/1250000), (6462809/5000000)⟩],
    .empty⟩

theorem checked2044 : row2044.check Seed.band04.val.rho (Seed.band04.val.signs[18]'(by decide +kernel)) 0 := by decide +kernel

def row2045 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2664717/5000000), (3292137/2000000), (3283461/2500000)⟩],
    .empty⟩

theorem checked2045 : row2045.check Seed.band04.val.rho (Seed.band04.val.signs[18]'(by decide +kernel)) 1 := by decide +kernel

def row2046 : ProjectionRecord :=
  ⟨.defect,
    [⟨(52923/100000), (8098413/5000000), (133443/100000)⟩],
    .empty⟩

theorem checked2046 : row2046.check Seed.band04.val.rho (Seed.band04.val.signs[18]'(by decide +kernel)) 2 := by decide +kernel

def row2047 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2613557/5000000), (994121/625000), (6752067/5000000)⟩],
    .empty⟩

theorem checked2047 : row2047.check Seed.band04.val.rho (Seed.band04.val.signs[18]'(by decide +kernel)) 3 := by decide +kernel

def row2048 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2614697/5000000), (15776643/10000000), (13800481/10000000)⟩],
    .empty⟩

theorem checked2048 : row2048.check Seed.band04.val.rho (Seed.band04.val.signs[18]'(by decide +kernel)) 4 := by decide +kernel

def row2049 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5207777/10000000), (7825063/5000000), (7043787/5000000)⟩],
    .empty⟩

theorem checked2049 : row2049.check Seed.band04.val.rho (Seed.band04.val.signs[18]'(by decide +kernel)) 5 := by decide +kernel

def row2050 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1041667/2000000), (7770143/5000000), (3596969/2500000)⟩,
     ⟨(3192071/10000000), (523679/625000), (1078297/1250000)⟩],
    .empty⟩

theorem checked2050 : row2050.check Seed.band04.val.rho (Seed.band04.val.signs[18]'(by decide +kernel)) 6 := by decide +kernel

def row2051 : ProjectionRecord :=
  ⟨.defect,
    [⟨(647699/1250000), (15393967/10000000), (3661343/2500000)⟩,
     ⟨(811131/2500000), (1647267/2000000), (2191741/2500000)⟩],
    .empty⟩

theorem checked2051 : row2051.check Seed.band04.val.rho (Seed.band04.val.signs[18]'(by decide +kernel)) 7 := by decide +kernel

def row2052 : ProjectionRecord :=
  ⟨.defect,
    [⟨(515263/1000000), (15238049/10000000), (1860939/1250000)⟩,
     ⟨(3296913/10000000), (8090831/10000000), (2225101/2500000)⟩],
    .empty⟩

theorem checked2052 : row2052.check Seed.band04.val.rho (Seed.band04.val.signs[18]'(by decide +kernel)) 8 := by decide +kernel

def row2053 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5121699/10000000), (7536387/5000000), (7556951/5000000)⟩,
     ⟨(166837/500000), (7943511/10000000), (1793751/2000000)⟩],
    .empty⟩

theorem checked2053 : row2053.check Seed.band04.val.rho (Seed.band04.val.signs[18]'(by decide +kernel)) 9 := by decide +kernel

def row2054 : ProjectionRecord :=
  ⟨.defect,
    [⟨(649187/1250000), (7449201/5000000), (7662097/5000000)⟩,
     ⟨(420827/1250000), (97619/125000), (8995187/10000000)⟩],
    .empty⟩

theorem checked2054 : row2054.check Seed.band04.val.rho (Seed.band04.val.signs[18]'(by decide +kernel)) 10 := by decide +kernel

def row2055 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5262939/10000000), (14715211/10000000), (3879521/2500000)⟩,
     ⟨(424273/1250000), (1918349/2500000), (2252973/2500000)⟩],
    .empty⟩

theorem checked2055 : row2055.check Seed.band04.val.rho (Seed.band04.val.signs[18]'(by decide +kernel)) 11 := by decide +kernel

def row2056 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(5328281/10000000), (7261747/5000000), (3923827/2500000)⟩,
     ⟨(3419299/10000000), (1883751/2500000), (563651/625000)⟩],
    .empty⟩

theorem checked2056 : row2056.check Seed.band04.val.rho (Seed.band04.val.signs[18]'(by decide +kernel)) 12 := by decide +kernel

def row2057 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(1072141/2000000), (14323567/10000000), (3151829/2000000)⟩,
     ⟨(106613/312500), (7390409/10000000), (2218241/2500000)⟩],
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

end Sharp.Step16.Projection
