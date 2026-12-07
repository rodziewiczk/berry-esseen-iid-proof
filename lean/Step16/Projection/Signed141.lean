module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1974 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1331937/2500000), (16148817/10000000), (16802151/10000000)⟩],
    .empty⟩

theorem checked1974 : row1974.check Seed.band04.val.rho (Seed.band04.val.signs[13]'(by decide +kernel)) 0 := by decide +kernel

def row1975 : ProjectionRecord :=
  ⟨.defect,
    [⟨(268793/500000), (7959359/5000000), (16909133/10000000)⟩],
    .empty⟩

theorem checked1975 : row1975.check Seed.band04.val.rho (Seed.band04.val.signs[13]'(by decide +kernel)) 1 := by decide +kernel

def row1976 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5419567/10000000), (243461/156250), (16995077/10000000)⟩],
    .empty⟩

theorem checked1976 : row1976.check Seed.band04.val.rho (Seed.band04.val.signs[13]'(by decide +kernel)) 2 := by decide +kernel

def row1977 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2729223/5000000), (60969/40000), (17060323/10000000)⟩],
    .empty⟩

theorem checked1977 : row1977.check Seed.band04.val.rho (Seed.band04.val.signs[13]'(by decide +kernel)) 3 := by decide +kernel

def row1978 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1373033/2500000), (372531/250000), (4276311/2500000)⟩],
    .empty⟩

theorem checked1978 : row1978.check Seed.band04.val.rho (Seed.band04.val.signs[13]'(by decide +kernel)) 4 := by decide +kernel

def row1979 : ProjectionRecord :=
  ⟨.defect,
    [⟨(690039/1250000), (14558761/10000000), (3426049/2000000)⟩],
    .empty⟩

theorem checked1979 : row1979.check Seed.band04.val.rho (Seed.band04.val.signs[13]'(by decide +kernel)) 5 := by decide +kernel

def row1980 : ProjectionRecord :=
  ⟨.defect,
    [⟨(221709/400000), (142151/100000), (17135749/10000000)⟩],
    .empty⟩

theorem checked1980 : row1980.check Seed.band04.val.rho (Seed.band04.val.signs[13]'(by decide +kernel)) 6 := by decide +kernel

def row1981 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5559159/10000000), (2774109/2000000), (17122201/10000000)⟩],
    .empty⟩

theorem checked1981 : row1981.check Seed.band04.val.rho (Seed.band04.val.signs[13]'(by decide +kernel)) 7 := by decide +kernel

def row1982 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1108919/2000000), (2699283/2000000), (8531949/5000000)⟩],
    .empty⟩

theorem checked1982 : row1982.check Seed.band04.val.rho (Seed.band04.val.signs[13]'(by decide +kernel)) 8 := by decide +kernel

def row1983 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5548607/10000000), (13150877/10000000), (17013781/10000000)⟩],
    .empty⟩

theorem checked1983 : row1983.check Seed.band04.val.rho (Seed.band04.val.signs[13]'(by decide +kernel)) 9 := by decide +kernel

def row1984 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5546279/10000000), (12815547/10000000), (4236507/2500000)⟩],
    .empty⟩

theorem checked1984 : row1984.check Seed.band04.val.rho (Seed.band04.val.signs[13]'(by decide +kernel)) 10 := by decide +kernel

def row1985 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5553593/10000000), (250593/200000), (84593/50000)⟩],
    .empty⟩

theorem checked1985 : row1985.check Seed.band04.val.rho (Seed.band04.val.signs[13]'(by decide +kernel)) 11 := by decide +kernel

def row1986 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(5603149/10000000), (6171983/5000000), (3405143/2000000)⟩],
    .empty⟩

theorem checked1986 : row1986.check Seed.band04.val.rho (Seed.band04.val.signs[13]'(by decide +kernel)) 12 := by decide +kernel

def row1987 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(86719/156250), (6054251/5000000), (16901909/10000000)⟩],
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

end Sharp.Step16.Projection
