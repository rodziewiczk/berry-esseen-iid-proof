module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1974 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5832543/10000000), (2038823/1250000), (8480729/5000000)⟩],
    .empty⟩

theorem checked1974 : row1974.check Seed.band04.val.rho (Seed.band04.val.signs[13]'(by decide +kernel)) 0 := by decide +kernel

def row1975 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5883907/10000000), (4019989/2500000), (8533309/5000000)⟩],
    .empty⟩

theorem checked1975 : row1975.check Seed.band04.val.rho (Seed.band04.val.signs[13]'(by decide +kernel)) 1 := by decide +kernel

def row1976 : ProjectionRecord :=
  ⟨.defect,
    [⟨(593057/1000000), (3935657/2500000), (686033/400000)⟩],
    .empty⟩

theorem checked1976 : row1976.check Seed.band04.val.rho (Seed.band04.val.signs[13]'(by decide +kernel)) 2 := by decide +kernel

def row1977 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2986039/5000000), (15403283/10000000), (860721/500000)⟩],
    .empty⟩

theorem checked1977 : row1977.check Seed.band04.val.rho (Seed.band04.val.signs[13]'(by decide +kernel)) 3 := by decide +kernel

def row1978 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6008039/10000000), (7531101/5000000), (17257777/10000000)⟩],
    .empty⟩

theorem checked1978 : row1978.check Seed.band04.val.rho (Seed.band04.val.signs[13]'(by decide +kernel)) 4 := by decide +kernel

def row1979 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6038119/10000000), (14719669/10000000), (8640649/5000000)⟩],
    .empty⟩

theorem checked1979 : row1979.check Seed.band04.val.rho (Seed.band04.val.signs[13]'(by decide +kernel)) 5 := by decide +kernel

def row1980 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1515509/2500000), (14375967/10000000), (1728541/1000000)⟩],
    .empty⟩

theorem checked1980 : row1980.check Seed.band04.val.rho (Seed.band04.val.signs[13]'(by decide +kernel)) 6 := by decide +kernel

def row1981 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6079561/10000000), (7015691/5000000), (2158819/1250000)⟩],
    .empty⟩

theorem checked1981 : row1981.check Seed.band04.val.rho (Seed.band04.val.signs[13]'(by decide +kernel)) 7 := by decide +kernel

def row1982 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6061889/10000000), (1706923/1250000), (4302321/2500000)⟩],
    .empty⟩

theorem checked1982 : row1982.check Seed.band04.val.rho (Seed.band04.val.signs[13]'(by decide +kernel)) 8 := by decide +kernel

def row1983 : ProjectionRecord :=
  ⟨.defect,
    [⟨(758267/1250000), (1330983/1000000), (3431607/2000000)⟩],
    .empty⟩

theorem checked1983 : row1983.check Seed.band04.val.rho (Seed.band04.val.signs[13]'(by decide +kernel)) 9 := by decide +kernel

def row1984 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3031801/5000000), (405257/312500), (1068077/625000)⟩,
     ⟨(3606469/10000000), (7163371/10000000), (9688379/10000000)⟩],
    .empty⟩

theorem checked1984 : row1984.check Seed.band04.val.rho (Seed.band04.val.signs[13]'(by decide +kernel)) 10 := by decide +kernel

def row1985 : ProjectionRecord :=
  ⟨.defect,
    [⟨(75869/125000), (1585051/1250000), (2132393/1250000)⟩,
     ⟨(723427/2000000), (1750699/2500000), (9653639/10000000)⟩],
    .empty⟩

theorem checked1985 : row1985.check Seed.band04.val.rho (Seed.band04.val.signs[13]'(by decide +kernel)) 11 := by decide +kernel

def row1986 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(1530659/2500000), (12495089/10000000), (8582889/5000000)⟩],
    .empty⟩

theorem checked1986 : row1986.check Seed.band04.val.rho (Seed.band04.val.signs[13]'(by decide +kernel)) 12 := by decide +kernel

def row1987 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(6063023/10000000), (6128711/5000000), (8519901/5000000)⟩],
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

end Sharp.Step15.Projection
