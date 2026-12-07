module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1974 : ProjectionRecord :=
  ⟨.defect,
    [⟨(613303/1250000), (800743/500000), (8335133/5000000)⟩],
    .empty⟩

theorem checked1974 : row1974.check Seed.band04.val.rho (Seed.band04.val.signs[13]'(by decide +kernel)) 0 := by decide +kernel

def row1975 : ProjectionRecord :=
  ⟨.defect,
    [⟨(618959/1250000), (7892599/5000000), (671151/400000)⟩],
    .empty⟩

theorem checked1975 : row1975.check Seed.band04.val.rho (Seed.band04.val.signs[13]'(by decide +kernel)) 1 := by decide +kernel

def row1976 : ProjectionRecord :=
  ⟨.defect,
    [⟨(624097/1250000), (1544807/1000000), (8433087/5000000)⟩],
    .empty⟩

theorem checked1976 : row1976.check Seed.band04.val.rho (Seed.band04.val.signs[13]'(by decide +kernel)) 2 := by decide +kernel

def row1977 : ProjectionRecord :=
  ⟨.defect,
    [⟨(251467/500000), (3021777/2000000), (8466401/5000000)⟩],
    .empty⟩

theorem checked1977 : row1977.check Seed.band04.val.rho (Seed.band04.val.signs[13]'(by decide +kernel)) 3 := by decide +kernel

def row1978 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5061021/10000000), (14767929/10000000), (4244759/2500000)⟩],
    .empty⟩

theorem checked1978 : row1978.check Seed.band04.val.rho (Seed.band04.val.signs[13]'(by decide +kernel)) 4 := by decide +kernel

def row1979 : ProjectionRecord :=
  ⟨.defect,
    [⟨(635941/1250000), (14425489/10000000), (4251319/2500000)⟩],
    .empty⟩

theorem checked1979 : row1979.check Seed.band04.val.rho (Seed.band04.val.signs[13]'(by decide +kernel)) 5 := by decide +kernel

def row1980 : ProjectionRecord :=
  ⟨.defect,
    [⟨(638577/1250000), (220029/156250), (340239/200000)⟩],
    .empty⟩

theorem checked1980 : row1980.check Seed.band04.val.rho (Seed.band04.val.signs[13]'(by decide +kernel)) 6 := by decide +kernel

def row1981 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1024817/2000000), (343433/250000), (16999499/10000000)⟩],
    .empty⟩

theorem checked1981 : row1981.check Seed.band04.val.rho (Seed.band04.val.signs[13]'(by decide +kernel)) 7 := by decide +kernel

def row1982 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2555979/5000000), (6682399/5000000), (16943719/10000000)⟩],
    .empty⟩

theorem checked1982 : row1982.check Seed.band04.val.rho (Seed.band04.val.signs[13]'(by decide +kernel)) 8 := by decide +kernel

def row1983 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5115759/10000000), (13019269/10000000), (2111819/1250000)⟩],
    .empty⟩

theorem checked1983 : row1983.check Seed.band04.val.rho (Seed.band04.val.signs[13]'(by decide +kernel)) 9 := by decide +kernel

def row1984 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1022721/2000000), (6344609/5000000), (8413841/5000000)⟩],
    .empty⟩

theorem checked1984 : row1984.check Seed.band04.val.rho (Seed.band04.val.signs[13]'(by decide +kernel)) 10 := by decide +kernel

def row1985 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5121871/10000000), (6202481/5000000), (16802509/10000000)⟩],
    .empty⟩

theorem checked1985 : row1985.check Seed.band04.val.rho (Seed.band04.val.signs[13]'(by decide +kernel)) 11 := by decide +kernel

def row1986 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1033663/2000000), (12218967/10000000), (2113753/1250000)⟩],
    .empty⟩

theorem checked1986 : row1986.check Seed.band04.val.rho (Seed.band04.val.signs[13]'(by decide +kernel)) 12 := by decide +kernel

def row1987 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1280131/2500000), (11985471/10000000), (2098517/1250000)⟩],
    .empty⟩

theorem checked1987 : row1987.check Seed.band04.val.rho (Seed.band04.val.signs[13]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed141 : SignedCertificate Seed.band04.val.rho
    (Seed.band04.val.signs[13]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row1974, checked1974⟩
  | ⟨1, _⟩ => ⟨row1975, checked1975⟩
  | ⟨2, _⟩ => ⟨row1976, checked1976⟩
  | ⟨3, _⟩ => ⟨row1977, checked1977⟩
  | ⟨4, _⟩ => ⟨row1978, checked1978⟩
  | ⟨5, _⟩ => ⟨row1979, checked1979⟩
  | ⟨6, _⟩ => ⟨row1980, checked1980⟩
  | ⟨7, _⟩ => ⟨row1981, checked1981⟩
  | ⟨8, _⟩ => ⟨row1982, checked1982⟩
  | ⟨9, _⟩ => ⟨row1983, checked1983⟩
  | ⟨10, _⟩ => ⟨row1984, checked1984⟩
  | ⟨11, _⟩ => ⟨row1985, checked1985⟩
  | ⟨12, _⟩ => ⟨row1986, checked1986⟩
  | ⟨13, _⟩ => ⟨row1987, checked1987⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Seventeen.Projection
