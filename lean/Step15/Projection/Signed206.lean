module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2884 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1370389/2000000), (8822417/5000000), (18036687/10000000)⟩],
    .empty⟩

theorem checked2884 : row2884.check Seed.band06.val.rho (Seed.band06.val.signs[14]'(by decide +kernel)) 0 := by decide +kernel

def row2885 : ProjectionRecord :=
  ⟨.defect,
    [⟨(218973/312500), (4379299/2500000), (731169/400000)⟩],
    .empty⟩

theorem checked2885 : row2885.check Seed.band06.val.rho (Seed.band06.val.signs[14]'(by decide +kernel)) 1 := by decide +kernel

def row2886 : ProjectionRecord :=
  ⟨.defect,
    [⟨(710033/1000000), (3417553/2000000), (4608789/2500000)⟩],
    .empty⟩

theorem checked2886 : row2886.check Seed.band06.val.rho (Seed.band06.val.signs[14]'(by decide +kernel)) 2 := by decide +kernel

def row2887 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1796129/2500000), (1665383/1000000), (18556171/10000000)⟩],
    .empty⟩

theorem checked2887 : row2887.check Seed.band06.val.rho (Seed.band06.val.signs[14]'(by decide +kernel)) 3 := by decide +kernel

def row2888 : ProjectionRecord :=
  ⟨.defect,
    [⟨(911341/1250000), (16246179/10000000), (2333923/1250000)⟩],
    .empty⟩

theorem checked2888 : row2888.check Seed.band06.val.rho (Seed.band06.val.signs[14]'(by decide +kernel)) 4 := by decide +kernel

def row2889 : ProjectionRecord :=
  ⟨.defect,
    [⟨(735387/1000000), (15805071/10000000), (3744937/2000000)⟩],
    .empty⟩

theorem checked2889 : row2889.check Seed.band06.val.rho (Seed.band06.val.signs[14]'(by decide +kernel)) 5 := by decide +kernel

def row2890 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3702657/5000000), (15361271/10000000), (2343213/1250000)⟩],
    .empty⟩

theorem checked2890 : row2890.check Seed.band06.val.rho (Seed.band06.val.signs[14]'(by decide +kernel)) 6 := by decide +kernel

def row2891 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3722241/5000000), (7457689/5000000), (18735411/10000000)⟩],
    .empty⟩

theorem checked2891 : row2891.check Seed.band06.val.rho (Seed.band06.val.signs[14]'(by decide +kernel)) 7 := by decide +kernel

def row2892 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7470947/10000000), (361739/250000), (18694817/10000000)⟩],
    .empty⟩

theorem checked2892 : row2892.check Seed.band06.val.rho (Seed.band06.val.signs[14]'(by decide +kernel)) 8 := by decide +kernel

def row2893 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3749203/5000000), (7030743/5000000), (9333089/5000000)⟩],
    .empty⟩

theorem checked2893 : row2893.check Seed.band06.val.rho (Seed.band06.val.signs[14]'(by decide +kernel)) 9 := by decide +kernel

def row2894 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1899877/2500000), (552887/400000), (3771711/2000000)⟩,
     ⟨(2134847/5000000), (7517193/10000000), (1046667/1000000)⟩],
    .empty⟩

theorem checked2894 : row2894.check Seed.band06.val.rho (Seed.band06.val.signs[14]'(by decide +kernel)) 10 := by decide +kernel

def row2895 : ProjectionRecord :=
  ⟨.defect,
    [⟨(954269/1250000), (2705679/2000000), (9488109/5000000)⟩,
     ⟨(4294279/10000000), (3659839/5000000), (65193/62500)⟩],
    .empty⟩

theorem checked2895 : row2895.check Seed.band06.val.rho (Seed.band06.val.signs[14]'(by decide +kernel)) 11 := by decide +kernel

def row2896 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(7710359/10000000), (1327389/1000000), (3821779/2000000)⟩],
    .empty⟩

theorem checked2896 : row2896.check Seed.band06.val.rho (Seed.band06.val.signs[14]'(by decide +kernel)) 12 := by decide +kernel

def row2897 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(7641297/10000000), (3244829/2500000), (4738359/2500000)⟩],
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

end Sharp.Step15.Projection
