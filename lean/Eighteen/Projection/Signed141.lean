module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1974 : ProjectionRecord :=
  ⟨.defect,
    [⟨(568453/1250000), (15897779/10000000), (4137887/2500000)⟩],
    .empty⟩

theorem checked1974 : row1974.check Seed.band04.val.rho (Seed.band04.val.signs[13]'(by decide +kernel)) 0 := by decide +kernel

def row1975 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4588027/10000000), (15673557/10000000), (16652373/10000000)⟩],
    .empty⟩

theorem checked1975 : row1975.check Seed.band04.val.rho (Seed.band04.val.signs[13]'(by decide +kernel)) 1 := by decide +kernel

def row1976 : ProjectionRecord :=
  ⟨.defect,
    [⟨(289017/625000), (766817/500000), (3346309/2000000)⟩],
    .empty⟩

theorem checked1976 : row1976.check Seed.band04.val.rho (Seed.band04.val.signs[13]'(by decide +kernel)) 2 := by decide +kernel

def row1977 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4655997/10000000), (14997033/10000000), (16789429/10000000)⟩],
    .empty⟩

theorem checked1977 : row1977.check Seed.band04.val.rho (Seed.band04.val.signs[13]'(by decide +kernel)) 3 := by decide +kernel

def row1978 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1170723/2500000), (3663981/2500000), (16826423/10000000)⟩],
    .empty⟩

theorem checked1978 : row1978.check Seed.band04.val.rho (Seed.band04.val.signs[13]'(by decide +kernel)) 4 := by decide +kernel

def row1979 : ProjectionRecord :=
  ⟨.defect,
    [⟨(940939/2000000), (14313303/10000000), (16842957/10000000)⟩],
    .empty⟩

theorem checked1979 : row1979.check Seed.band04.val.rho (Seed.band04.val.signs[13]'(by decide +kernel)) 5 := by decide +kernel

def row1980 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4721191/10000000), (698473/500000), (420987/250000)⟩],
    .empty⟩

theorem checked1980 : row1980.check Seed.band04.val.rho (Seed.band04.val.signs[13]'(by decide +kernel)) 6 := by decide +kernel

def row1981 : ProjectionRecord :=
  ⟨.defect,
    [⟨(942569/2000000), (2719751/2000000), (8396429/5000000)⟩],
    .empty⟩

theorem checked1981 : row1981.check Seed.band04.val.rho (Seed.band04.val.signs[13]'(by decide +kernel)) 7 := by decide +kernel

def row1982 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2359127/5000000), (6626639/5000000), (16750929/10000000)⟩],
    .empty⟩

theorem checked1982 : row1982.check Seed.band04.val.rho (Seed.band04.val.signs[13]'(by decide +kernel)) 8 := by decide +kernel

def row1983 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1179491/2500000), (12911477/10000000), (16690409/10000000)⟩],
    .empty⟩

theorem checked1983 : row1983.check Seed.band04.val.rho (Seed.band04.val.signs[13]'(by decide +kernel)) 9 := by decide +kernel

def row1984 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4692749/10000000), (1569591/1250000), (16588807/10000000)⟩],
    .empty⟩

theorem checked1984 : row1984.check Seed.band04.val.rho (Seed.band04.val.signs[13]'(by decide +kernel)) 10 := by decide +kernel

def row1985 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4716629/10000000), (3074641/2500000), (16575501/10000000)⟩],
    .empty⟩

theorem checked1985 : row1985.check Seed.band04.val.rho (Seed.band04.val.signs[13]'(by decide +kernel)) 11 := by decide +kernel

def row1986 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2362869/5000000), (3018231/2500000), (16633113/10000000)⟩],
    .empty⟩

theorem checked1986 : row1986.check Seed.band04.val.rho (Seed.band04.val.signs[13]'(by decide +kernel)) 12 := by decide +kernel

def row1987 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4688329/10000000), (11855321/10000000), (4126763/2500000)⟩],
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

end Sharp.Eighteen.Projection
