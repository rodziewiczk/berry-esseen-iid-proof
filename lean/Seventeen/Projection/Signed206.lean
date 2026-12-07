module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2884 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5760111/10000000), (17330127/10000000), (17724817/10000000)⟩],
    .empty⟩

theorem checked2884 : row2884.check Seed.band06.val.rho (Seed.band06.val.signs[14]'(by decide +kernel)) 0 := by decide +kernel

def row2885 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5884981/10000000), (2149141/1250000), (17960919/10000000)⟩],
    .empty⟩

theorem checked2885 : row2885.check Seed.band06.val.rho (Seed.band06.val.signs[14]'(by decide +kernel)) 1 := by decide +kernel

def row2886 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1491759/2500000), (523881/312500), (18121819/10000000)⟩],
    .empty⟩

theorem checked2886 : row2886.check Seed.band06.val.rho (Seed.band06.val.signs[14]'(by decide +kernel)) 2 := by decide +kernel

def row2887 : ProjectionRecord :=
  ⟨.defect,
    [⟨(120823/200000), (8165331/5000000), (18247513/10000000)⟩],
    .empty⟩

theorem checked2887 : row2887.check Seed.band06.val.rho (Seed.band06.val.signs[14]'(by decide +kernel)) 3 := by decide +kernel

def row2888 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3066373/5000000), (15922019/10000000), (1836579/1000000)⟩],
    .empty⟩

theorem checked2888 : row2888.check Seed.band06.val.rho (Seed.band06.val.signs[14]'(by decide +kernel)) 4 := by decide +kernel

def row2889 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1237667/2000000), (774059/500000), (18423199/10000000)⟩],
    .empty⟩

theorem checked2889 : row2889.check Seed.band06.val.rho (Seed.band06.val.signs[14]'(by decide +kernel)) 5 := by decide +kernel

def row2890 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1558409/2500000), (1503759/1000000), (4612011/2500000)⟩],
    .empty⟩

theorem checked2890 : row2890.check Seed.band06.val.rho (Seed.band06.val.signs[14]'(by decide +kernel)) 6 := by decide +kernel

def row2891 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1253629/2000000), (7295931/5000000), (9220649/5000000)⟩],
    .empty⟩

theorem checked2891 : row2891.check Seed.band06.val.rho (Seed.band06.val.signs[14]'(by decide +kernel)) 7 := by decide +kernel

def row2892 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6291491/10000000), (1768273/1250000), (18403979/10000000)⟩],
    .empty⟩

theorem checked2892 : row2892.check Seed.band06.val.rho (Seed.band06.val.signs[14]'(by decide +kernel)) 8 := by decide +kernel

def row2893 : ProjectionRecord :=
  ⟨.defect,
    [⟨(789649/1250000), (1374183/1000000), (4594917/2500000)⟩],
    .empty⟩

theorem checked2893 : row2893.check Seed.band06.val.rho (Seed.band06.val.signs[14]'(by decide +kernel)) 9 := by decide +kernel

def row2894 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6405737/10000000), (6755071/5000000), (1857363/1000000)⟩],
    .empty⟩

theorem checked2894 : row2894.check Seed.band06.val.rho (Seed.band06.val.signs[14]'(by decide +kernel)) 10 := by decide +kernel

def row2895 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1289517/2000000), (3306899/2500000), (18703053/10000000)⟩],
    .empty⟩

theorem checked2895 : row2895.check Seed.band06.val.rho (Seed.band06.val.signs[14]'(by decide +kernel)) 11 := by decide +kernel

def row2896 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6514271/10000000), (6486047/5000000), (18836869/10000000)⟩],
    .empty⟩

theorem checked2896 : row2896.check Seed.band06.val.rho (Seed.band06.val.signs[14]'(by decide +kernel)) 12 := by decide +kernel

def row2897 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(1614263/2500000), (12679953/10000000), (233547/125000)⟩],
    .empty⟩

theorem checked2897 : row2897.check Seed.band06.val.rho (Seed.band06.val.signs[14]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed206 : SignedCertificate Seed.band06.val.rho
    (Seed.band06.val.signs[14]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row2884, checked2884⟩
  | ⟨1, _⟩ => ⟨row2885, checked2885⟩
  | ⟨2, _⟩ => ⟨row2886, checked2886⟩
  | ⟨3, _⟩ => ⟨row2887, checked2887⟩
  | ⟨4, _⟩ => ⟨row2888, checked2888⟩
  | ⟨5, _⟩ => ⟨row2889, checked2889⟩
  | ⟨6, _⟩ => ⟨row2890, checked2890⟩
  | ⟨7, _⟩ => ⟨row2891, checked2891⟩
  | ⟨8, _⟩ => ⟨row2892, checked2892⟩
  | ⟨9, _⟩ => ⟨row2893, checked2893⟩
  | ⟨10, _⟩ => ⟨row2894, checked2894⟩
  | ⟨11, _⟩ => ⟨row2895, checked2895⟩
  | ⟨12, _⟩ => ⟨row2896, checked2896⟩
  | ⟨13, _⟩ => ⟨row2897, checked2897⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Seventeen.Projection
