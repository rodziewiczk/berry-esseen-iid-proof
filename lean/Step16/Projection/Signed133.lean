module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1862 : ProjectionRecord :=
  ⟨.defect,
    [⟨(983129/1000000), (16334261/10000000), (2617907/1000000)⟩],
    .empty⟩

theorem checked1862 : row1862.check Seed.band04.val.rho (Seed.band04.val.signs[5]'(by decide +kernel)) 0 := by decide +kernel

def row1863 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4919261/5000000), (16162087/10000000), (26077869/10000000)⟩],
    .empty⟩

theorem checked1863 : row1863.check Seed.band04.val.rho (Seed.band04.val.signs[5]'(by decide +kernel)) 1 := by decide +kernel

def row1864 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4908207/5000000), (3974619/2500000), (1297263/500000)⟩],
    .empty⟩

theorem checked1864 : row1864.check Seed.band04.val.rho (Seed.band04.val.signs[5]'(by decide +kernel)) 2 := by decide +kernel

def row1865 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4907337/5000000), (15661271/10000000), (25825357/10000000)⟩],
    .empty⟩

theorem checked1865 : row1865.check Seed.band04.val.rho (Seed.band04.val.signs[5]'(by decide +kernel)) 3 := by decide +kernel

def row1866 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1956773/2000000), (15398711/10000000), (12837453/5000000)⟩],
    .empty⟩

theorem checked1866 : row1866.check Seed.band04.val.rho (Seed.band04.val.signs[5]'(by decide +kernel)) 4 := by decide +kernel

def row1867 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9773241/10000000), (3032477/2000000), (25537257/10000000)⟩],
    .empty⟩

theorem checked1867 : row1867.check Seed.band04.val.rho (Seed.band04.val.signs[5]'(by decide +kernel)) 5 := by decide +kernel

def row1868 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2430003/2500000), (2977353/2000000), (5071569/2000000)⟩],
    .empty⟩

theorem checked1868 : row1868.check Seed.band04.val.rho (Seed.band04.val.signs[5]'(by decide +kernel)) 6 := by decide +kernel

def row1869 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1935303/2000000), (7313811/5000000), (25182479/10000000)⟩],
    .empty⟩

theorem checked1869 : row1869.check Seed.band04.val.rho (Seed.band04.val.signs[5]'(by decide +kernel)) 7 := by decide +kernel

def row1870 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9652879/10000000), (14402457/10000000), (2502001/1000000)⟩],
    .empty⟩

theorem checked1870 : row1870.check Seed.band04.val.rho (Seed.band04.val.signs[5]'(by decide +kernel)) 8 := by decide +kernel

def row1871 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4794269/5000000), (14141453/10000000), (24818157/10000000)⟩],
    .empty⟩

theorem checked1871 : row1871.check Seed.band04.val.rho (Seed.band04.val.signs[5]'(by decide +kernel)) 9 := by decide +kernel

def row1872 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4766417/5000000), (13893949/10000000), (3077473/1250000)⟩],
    .empty⟩

theorem checked1872 : row1872.check Seed.band04.val.rho (Seed.band04.val.signs[5]'(by decide +kernel)) 10 := by decide +kernel

def row1873 : ProjectionRecord :=
  ⟨.defect,
    [⟨(474837/500000), (213607/156250), (24434439/10000000)⟩],
    .empty⟩

theorem checked1873 : row1873.check Seed.band04.val.rho (Seed.band04.val.signs[5]'(by decide +kernel)) 11 := by decide +kernel

def row1874 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9426001/10000000), (1678153/1250000), (4840823/2000000)⟩],
    .empty⟩

theorem checked1874 : row1874.check Seed.band04.val.rho (Seed.band04.val.signs[5]'(by decide +kernel)) 12 := by decide +kernel

def row1875 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4611067/5000000), (6584761/5000000), (591643/250000)⟩],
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

end Sharp.Step16.Projection
