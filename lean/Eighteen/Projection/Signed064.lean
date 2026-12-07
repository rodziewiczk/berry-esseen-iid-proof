module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row896 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7750593/10000000), (13790997/10000000), (25356243/10000000)⟩],
    .empty⟩

theorem checked896 : row896.check Seed.band02.val.rho (Seed.band02.val.signs[0]'(by decide +kernel)) 0 := by decide +kernel

def row897 : ProjectionRecord :=
  ⟨.defect,
    [⟨(774867/1000000), (6890367/5000000), (12663173/5000000)⟩],
    .empty⟩

theorem checked897 : row897.check Seed.band02.val.rho (Seed.band02.val.signs[0]'(by decide +kernel)) 1 := by decide +kernel

def row898 : ProjectionRecord :=
  ⟨.defect,
    [⟨(774657/1000000), (13770019/10000000), (3161999/1250000)⟩],
    .empty⟩

theorem checked898 : row898.check Seed.band02.val.rho (Seed.band02.val.signs[0]'(by decide +kernel)) 2 := by decide +kernel

def row899 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7727417/10000000), (6868841/5000000), (5049327/2000000)⟩],
    .empty⟩

theorem checked899 : row899.check Seed.band02.val.rho (Seed.band02.val.signs[0]'(by decide +kernel)) 3 := by decide +kernel

def row900 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1544993/2000000), (13726099/10000000), (2521539/1000000)⟩],
    .empty⟩

theorem checked900 : row900.check Seed.band02.val.rho (Seed.band02.val.signs[0]'(by decide +kernel)) 4 := by decide +kernel

def row901 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3861169/5000000), (13689207/10000000), (5036739/2000000)⟩],
    .empty⟩

theorem checked901 : row901.check Seed.band02.val.rho (Seed.band02.val.signs[0]'(by decide +kernel)) 5 := by decide +kernel

def row902 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1543907/2000000), (1705327/1250000), (12575777/5000000)⟩],
    .empty⟩

theorem checked902 : row902.check Seed.band02.val.rho (Seed.band02.val.signs[0]'(by decide +kernel)) 6 := by decide +kernel

def row903 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7716557/10000000), (6798031/5000000), (3139871/1250000)⟩],
    .empty⟩

theorem checked903 : row903.check Seed.band02.val.rho (Seed.band02.val.signs[0]'(by decide +kernel)) 7 := by decide +kernel

def row904 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3856703/5000000), (6774773/5000000), (12542971/5000000)⟩],
    .empty⟩

theorem checked904 : row904.check Seed.band02.val.rho (Seed.band02.val.signs[0]'(by decide +kernel)) 8 := by decide +kernel

def row905 : ProjectionRecord :=
  ⟨.defect,
    [⟨(961677/1250000), (1350307/1000000), (4999853/2000000)⟩],
    .empty⟩

theorem checked905 : row905.check Seed.band02.val.rho (Seed.band02.val.signs[0]'(by decide +kernel)) 9 := by decide +kernel

def row906 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3835353/5000000), (6728317/5000000), (6225983/2500000)⟩],
    .empty⟩

theorem checked906 : row906.check Seed.band02.val.rho (Seed.band02.val.signs[0]'(by decide +kernel)) 10 := by decide +kernel

def row907 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1907779/2500000), (13389347/10000000), (38734/15625)⟩],
    .empty⟩

theorem checked907 : row907.check Seed.band02.val.rho (Seed.band02.val.signs[0]'(by decide +kernel)) 11 := by decide +kernel

def row908 : ProjectionRecord :=
  ⟨.defect,
    [⟨(76081/100000), (13343009/10000000), (12346731/5000000)⟩],
    .empty⟩

theorem checked908 : row908.check Seed.band02.val.rho (Seed.band02.val.signs[0]'(by decide +kernel)) 12 := by decide +kernel

def row909 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3792469/5000000), (6648357/5000000), (24596697/10000000)⟩],
    .empty⟩

theorem checked909 : row909.check Seed.band02.val.rho (Seed.band02.val.signs[0]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed064 : SignedCertificate Seed.band02.val.rho
    (Seed.band02.val.signs[0]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row896, checked896⟩
  | ⟨1, _⟩ => ⟨row897, checked897⟩
  | ⟨2, _⟩ => ⟨row898, checked898⟩
  | ⟨3, _⟩ => ⟨row899, checked899⟩
  | ⟨4, _⟩ => ⟨row900, checked900⟩
  | ⟨5, _⟩ => ⟨row901, checked901⟩
  | ⟨6, _⟩ => ⟨row902, checked902⟩
  | ⟨7, _⟩ => ⟨row903, checked903⟩
  | ⟨8, _⟩ => ⟨row904, checked904⟩
  | ⟨9, _⟩ => ⟨row905, checked905⟩
  | ⟨10, _⟩ => ⟨row906, checked906⟩
  | ⟨11, _⟩ => ⟨row907, checked907⟩
  | ⟨12, _⟩ => ⟨row908, checked908⟩
  | ⟨13, _⟩ => ⟨row909, checked909⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Eighteen.Projection
