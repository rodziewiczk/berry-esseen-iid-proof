module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1862 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8536509/10000000), (16108627/10000000), (25983469/10000000)⟩],
    .empty⟩

theorem checked1862 : row1862.check Seed.band04.val.rho (Seed.band04.val.signs[5]'(by decide +kernel)) 0 := by decide +kernel

def row1863 : ProjectionRecord :=
  ⟨.defect,
    [⟨(854271/1000000), (1593741/1000000), (25883349/10000000)⟩],
    .empty⟩

theorem checked1863 : row1863.check Seed.band04.val.rho (Seed.band04.val.signs[5]'(by decide +kernel)) 1 := by decide +kernel

def row1864 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2131391/2500000), (1567753/1000000), (25754263/10000000)⟩],
    .empty⟩

theorem checked1864 : row1864.check Seed.band04.val.rho (Seed.band04.val.signs[5]'(by decide +kernel)) 2 := by decide +kernel

def row1865 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8523813/10000000), (3860299/2500000), (25635343/10000000)⟩],
    .empty⟩

theorem checked1865 : row1865.check Seed.band04.val.rho (Seed.band04.val.signs[5]'(by decide +kernel)) 3 := by decide +kernel

def row1866 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8498927/10000000), (15182333/10000000), (1019531/400000)⟩],
    .empty⟩

theorem checked1866 : row1866.check Seed.band04.val.rho (Seed.band04.val.signs[5]'(by decide +kernel)) 4 := by decide +kernel

def row1867 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8489309/10000000), (1494689/1000000), (25351521/10000000)⟩],
    .empty⟩

theorem checked1867 : row1867.check Seed.band04.val.rho (Seed.band04.val.signs[5]'(by decide +kernel)) 5 := by decide +kernel

def row1868 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4222929/5000000), (14676351/10000000), (25176583/10000000)⟩],
    .empty⟩

theorem checked1868 : row1868.check Seed.band04.val.rho (Seed.band04.val.signs[5]'(by decide +kernel)) 6 := by decide +kernel

def row1869 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8409677/10000000), (14429093/10000000), (2500439/1000000)⟩],
    .empty⟩

theorem checked1869 : row1869.check Seed.band04.val.rho (Seed.band04.val.signs[5]'(by decide +kernel)) 7 := by decide +kernel

def row1870 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4194271/5000000), (710239/500000), (12421343/5000000)⟩],
    .empty⟩

theorem checked1870 : row1870.check Seed.band04.val.rho (Seed.band04.val.signs[5]'(by decide +kernel)) 8 := by decide +kernel

def row1871 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2083807/2500000), (13948663/10000000), (3080643/1250000)⟩],
    .empty⟩

theorem checked1871 : row1871.check Seed.band04.val.rho (Seed.band04.val.signs[5]'(by decide +kernel)) 9 := by decide +kernel

def row1872 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8288189/10000000), (1713077/1250000), (152811/62500)⟩],
    .empty⟩

theorem checked1872 : row1872.check Seed.band04.val.rho (Seed.band04.val.signs[5]'(by decide +kernel)) 10 := by decide +kernel

def row1873 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8256039/10000000), (3370599/2500000), (24265067/10000000)⟩],
    .empty⟩

theorem checked1873 : row1873.check Seed.band04.val.rho (Seed.band04.val.signs[5]'(by decide +kernel)) 11 := by decide +kernel

def row1874 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8195667/10000000), (6620109/5000000), (961503/400000)⟩],
    .empty⟩

theorem checked1874 : row1874.check Seed.band04.val.rho (Seed.band04.val.signs[5]'(by decide +kernel)) 12 := by decide +kernel

def row1875 : ProjectionRecord :=
  ⟨.defect,
    [⟨(320749/400000), (20783/16000), (11751147/5000000)⟩],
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

end Sharp.Eighteen.Projection
