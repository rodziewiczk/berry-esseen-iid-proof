module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1862 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10648317/10000000), (16483393/10000000), (26308451/10000000)⟩],
    .empty⟩

theorem checked1862 : row1862.check Seed.band04.val.rho (Seed.band04.val.signs[5]'(by decide +kernel)) 0 := by decide +kernel

def row1863 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10656199/10000000), (16310599/10000000), (13103271/5000000)⟩],
    .empty⟩

theorem checked1863 : row1863.check Seed.band04.val.rho (Seed.band04.val.signs[5]'(by decide +kernel)) 1 := by decide +kernel

def row1864 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2126131/2000000), (16044621/10000000), (1042867/400000)⟩],
    .empty⟩

theorem checked1864 : row1864.check Seed.band04.val.rho (Seed.band04.val.signs[5]'(by decide +kernel)) 2 := by decide +kernel

def row1865 : ProjectionRecord :=
  ⟨.defect,
    [⟨(212579/200000), (7903427/5000000), (25951129/10000000)⟩],
    .empty⟩

theorem checked1865 : row1865.check Seed.band04.val.rho (Seed.band04.val.signs[5]'(by decide +kernel)) 3 := by decide +kernel

def row1866 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1059413/1000000), (3885487/2500000), (25798511/10000000)⟩],
    .empty⟩

theorem checked1866 : row1866.check Seed.band04.val.rho (Seed.band04.val.signs[5]'(by decide +kernel)) 4 := by decide +kernel

def row1867 : ProjectionRecord :=
  ⟨.defect,
    [⟨(661433/625000), (15305053/10000000), (25660279/10000000)⟩],
    .empty⟩

theorem checked1867 : row1867.check Seed.band04.val.rho (Seed.band04.val.signs[5]'(by decide +kernel)) 5 := by decide +kernel

def row1868 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10523239/10000000), (15026321/10000000), (12739047/5000000)⟩],
    .empty⟩

theorem checked1868 : row1868.check Seed.band04.val.rho (Seed.band04.val.signs[5]'(by decide +kernel)) 6 := by decide +kernel

def row1869 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5237449/5000000), (3690943/2500000), (5060139/2000000)⟩],
    .empty⟩

theorem checked1869 : row1869.check Seed.band04.val.rho (Seed.band04.val.signs[5]'(by decide +kernel)) 7 := by decide +kernel

def row1870 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5224889/5000000), (14533749/10000000), (25137731/10000000)⟩],
    .empty⟩

theorem checked1870 : row1870.check Seed.band04.val.rho (Seed.band04.val.signs[5]'(by decide +kernel)) 8 := by decide +kernel

def row1871 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10378223/10000000), (891859/625000), (24933207/10000000)⟩],
    .empty⟩

theorem checked1871 : row1871.check Seed.band04.val.rho (Seed.band04.val.signs[5]'(by decide +kernel)) 9 := by decide +kernel

def row1872 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5158433/5000000), (14020041/10000000), (24732919/10000000)⟩],
    .empty⟩

theorem checked1872 : row1872.check Seed.band04.val.rho (Seed.band04.val.signs[5]'(by decide +kernel)) 10 := by decide +kernel

def row1873 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5139207/5000000), (1724547/1250000), (4909431/2000000)⟩,
     ⟨(3584167/5000000), (2340257/2500000), (14934701/10000000)⟩],
    .empty⟩

theorem checked1873 : row1873.check Seed.band04.val.rho (Seed.band04.val.signs[5]'(by decide +kernel)) 11 := by decide +kernel

def row1874 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2040199/2000000), (13548559/10000000), (1215751/500000)⟩,
     ⟨(7135027/10000000), (368137/400000), (925381/625000)⟩],
    .empty⟩

theorem checked1874 : row1874.check Seed.band04.val.rho (Seed.band04.val.signs[5]'(by decide +kernel)) 12 := by decide +kernel

def row1875 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(4990157/5000000), (6644931/5000000), (23774743/10000000)⟩],
    .empty⟩

theorem checked1875 : row1875.check Seed.band04.val.rho (Seed.band04.val.signs[5]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed133 : SignedCertificate Seed.band04.val.rho
    (Seed.band04.val.signs[5]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row1862, checked1862⟩
  | ⟨1, _⟩ => ⟨row1863, checked1863⟩
  | ⟨2, _⟩ => ⟨row1864, checked1864⟩
  | ⟨3, _⟩ => ⟨row1865, checked1865⟩
  | ⟨4, _⟩ => ⟨row1866, checked1866⟩
  | ⟨5, _⟩ => ⟨row1867, checked1867⟩
  | ⟨6, _⟩ => ⟨row1868, checked1868⟩
  | ⟨7, _⟩ => ⟨row1869, checked1869⟩
  | ⟨8, _⟩ => ⟨row1870, checked1870⟩
  | ⟨9, _⟩ => ⟨row1871, checked1871⟩
  | ⟨10, _⟩ => ⟨row1872, checked1872⟩
  | ⟨11, _⟩ => ⟨row1873, checked1873⟩
  | ⟨12, _⟩ => ⟨row1874, checked1874⟩
  | ⟨13, _⟩ => ⟨row1875, checked1875⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step15.Projection
