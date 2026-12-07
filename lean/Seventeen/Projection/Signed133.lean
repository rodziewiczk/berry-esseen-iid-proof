module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1862 : ProjectionRecord :=
  ⟨.defect,
    [⟨(570989/625000), (16211111/10000000), (26072303/10000000)⟩],
    .empty⟩

theorem checked1862 : row1862.check Seed.band04.val.rho (Seed.band04.val.signs[5]'(by decide +kernel)) 0 := by decide +kernel

def row1863 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4571251/5000000), (501233/312500), (2597169/1000000)⟩],
    .empty⟩

theorem checked1863 : row1863.check Seed.band04.val.rho (Seed.band04.val.signs[5]'(by decide +kernel)) 1 := by decide +kernel

def row1864 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9123137/10000000), (15777857/10000000), (25840987/10000000)⟩],
    .empty⟩

theorem checked1864 : row1864.check Seed.band04.val.rho (Seed.band04.val.signs[5]'(by decide +kernel)) 2 := by decide +kernel

def row1865 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1140173/1250000), (15541123/10000000), (12860809/5000000)⟩],
    .empty⟩

theorem checked1865 : row1865.check Seed.band04.val.rho (Seed.band04.val.signs[5]'(by decide +kernel)) 3 := by decide +kernel

def row1866 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9093827/10000000), (7640279/5000000), (25572997/10000000)⟩],
    .empty⟩

theorem checked1866 : row1866.check Seed.band04.val.rho (Seed.band04.val.signs[5]'(by decide +kernel)) 4 := by decide +kernel

def row1867 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9083729/10000000), (15044709/10000000), (12717917/5000000)⟩],
    .empty⟩

theorem checked1867 : row1867.check Seed.band04.val.rho (Seed.band04.val.signs[5]'(by decide +kernel)) 5 := by decide +kernel

def row1868 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9035827/10000000), (7385899/5000000), (5051763/2000000)⟩],
    .empty⟩

theorem checked1868 : row1868.check Seed.band04.val.rho (Seed.band04.val.signs[5]'(by decide +kernel)) 6 := by decide +kernel

def row1869 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8996319/10000000), (14519109/10000000), (12542583/5000000)⟩],
    .empty⟩

theorem checked1869 : row1869.check Seed.band04.val.rho (Seed.band04.val.signs[5]'(by decide +kernel)) 7 := by decide +kernel

def row1870 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4487001/5000000), (2858881/2000000), (24923111/10000000)⟩],
    .empty⟩

theorem checked1870 : row1870.check Seed.band04.val.rho (Seed.band04.val.signs[5]'(by decide +kernel)) 8 := by decide +kernel

def row1871 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2228913/2500000), (1754501/1250000), (6180891/2500000)⟩],
    .empty⟩

theorem checked1871 : row1871.check Seed.band04.val.rho (Seed.band04.val.signs[5]'(by decide +kernel)) 9 := by decide +kernel

def row1872 : ProjectionRecord :=
  ⟨.defect,
    [⟨(177293/200000), (1379037/1000000), (3065851/1250000)⟩],
    .empty⟩

theorem checked1872 : row1872.check Seed.band04.val.rho (Seed.band04.val.signs[5]'(by decide +kernel)) 10 := by decide +kernel

def row1873 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4415321/5000000), (2713549/2000000), (4868363/2000000)⟩],
    .empty⟩

theorem checked1873 : row1873.check Seed.band04.val.rho (Seed.band04.val.signs[5]'(by decide +kernel)) 11 := by decide +kernel

def row1874 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2191377/2500000), (13323981/10000000), (24113023/10000000)⟩],
    .empty⟩

theorem checked1874 : row1874.check Seed.band04.val.rho (Seed.band04.val.signs[5]'(by decide +kernel)) 12 := by decide +kernel

def row1875 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8576063/10000000), (104567/80000), (23576281/10000000)⟩],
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

end Sharp.Seventeen.Projection
