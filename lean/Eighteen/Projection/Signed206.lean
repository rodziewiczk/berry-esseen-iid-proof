module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2884 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5385157/10000000), (8679211/5000000), (17705691/10000000)⟩],
    .empty⟩

theorem checked2884 : row2884.check Seed.band06.val.rho (Seed.band06.val.signs[14]'(by decide +kernel)) 0 := by decide +kernel

def row2885 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1366279/2500000), (17068873/10000000), (4471981/2500000)⟩],
    .empty⟩

theorem checked2885 : row2885.check Seed.band06.val.rho (Seed.band06.val.signs[14]'(by decide +kernel)) 1 := by decide +kernel

def row2886 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5561389/10000000), (4166791/2500000), (18059867/10000000)⟩],
    .empty⟩

theorem checked2886 : row2886.check Seed.band06.val.rho (Seed.band06.val.signs[14]'(by decide +kernel)) 2 := by decide +kernel

def row2887 : ProjectionRecord :=
  ⟨.defect,
    [⟨(562623/1000000), (2029183/1250000), (4542313/2500000)⟩],
    .empty⟩

theorem checked2887 : row2887.check Seed.band06.val.rho (Seed.band06.val.signs[14]'(by decide +kernel)) 3 := by decide +kernel

def row2888 : ProjectionRecord :=
  ⟨.defect,
    [⟨(568219/1000000), (15795727/10000000), (9121843/5000000)⟩],
    .empty⟩

theorem checked2888 : row2888.check Seed.band06.val.rho (Seed.band06.val.signs[14]'(by decide +kernel)) 4 := by decide +kernel

def row2889 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5728587/10000000), (3838641/2500000), (9142053/5000000)⟩],
    .empty⟩

theorem checked2889 : row2889.check Seed.band06.val.rho (Seed.band06.val.signs[14]'(by decide +kernel)) 5 := by decide +kernel

def row2890 : ProjectionRecord :=
  ⟨.defect,
    [⟨(46119/80000), (14910589/10000000), (1143219/625000)⟩],
    .empty⟩

theorem checked2890 : row2890.check Seed.band06.val.rho (Seed.band06.val.signs[14]'(by decide +kernel)) 6 := by decide +kernel

def row2891 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1158127/2000000), (14464419/10000000), (2283363/1250000)⟩],
    .empty⟩

theorem checked2891 : row2891.check Seed.band06.val.rho (Seed.band06.val.signs[14]'(by decide +kernel)) 7 := by decide +kernel

def row2892 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2891097/5000000), (13990571/10000000), (363737/200000)⟩],
    .empty⟩

theorem checked2892 : row2892.check Seed.band06.val.rho (Seed.band06.val.signs[14]'(by decide +kernel)) 8 := by decide +kernel

def row2893 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5823757/10000000), (13619707/10000000), (4542423/2500000)⟩],
    .empty⟩

theorem checked2893 : row2893.check Seed.band06.val.rho (Seed.band06.val.signs[14]'(by decide +kernel)) 9 := by decide +kernel

def row2894 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5898997/10000000), (13387053/10000000), (18342561/10000000)⟩],
    .empty⟩

theorem checked2894 : row2894.check Seed.band06.val.rho (Seed.band06.val.signs[14]'(by decide +kernel)) 10 := by decide +kernel

def row2895 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1187337/2000000), (3277751/2500000), (1153543/625000)⟩],
    .empty⟩

theorem checked2895 : row2895.check Seed.band06.val.rho (Seed.band06.val.signs[14]'(by decide +kernel)) 11 := by decide +kernel

def row2896 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2984773/5000000), (12830081/10000000), (185461/100000)⟩],
    .empty⟩

theorem checked2896 : row2896.check Seed.band06.val.rho (Seed.band06.val.signs[14]'(by decide +kernel)) 12 := by decide +kernel

def row2897 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2959049/5000000), (12537913/10000000), (18396497/10000000)⟩],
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

end Sharp.Eighteen.Projection
