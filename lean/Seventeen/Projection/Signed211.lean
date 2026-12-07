module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2954 : ProjectionRecord :=
  ⟨.defect,
    [⟨(264509/400000), (4588187/2500000), (14024139/10000000)⟩],
    .empty⟩

theorem checked2954 : row2954.check Seed.band06.val.rho (Seed.band06.val.signs[19]'(by decide +kernel)) 0 := by decide +kernel

def row2955 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6635129/10000000), (18265029/10000000), (3577209/2500000)⟩],
    .empty⟩

theorem checked2955 : row2955.check Seed.band06.val.rho (Seed.band06.val.signs[19]'(by decide +kernel)) 1 := by decide +kernel

def row2956 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6585141/10000000), (17939057/10000000), (14595771/10000000)⟩],
    .empty⟩

theorem checked2956 : row2956.check Seed.band06.val.rho (Seed.band06.val.signs[19]'(by decide +kernel)) 2 := by decide +kernel

def row2957 : ProjectionRecord :=
  ⟨.defect,
    [⟨(164523/250000), (8874217/5000000), (3743811/2500000)⟩],
    .empty⟩

theorem checked2957 : row2957.check Seed.band06.val.rho (Seed.band06.val.signs[19]'(by decide +kernel)) 3 := by decide +kernel

def row2958 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6581591/10000000), (3528217/2000000), (963243/625000)⟩],
    .empty⟩

theorem checked2958 : row2958.check Seed.band06.val.rho (Seed.band06.val.signs[19]'(by decide +kernel)) 4 := by decide +kernel

def row2959 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6588843/10000000), (547779/312500), (633561/400000)⟩],
    .empty⟩

theorem checked2959 : row2959.check Seed.band06.val.rho (Seed.band06.val.signs[19]'(by decide +kernel)) 5 := by decide +kernel

def row2960 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1645349/2500000), (17391627/10000000), (16233779/10000000)⟩],
    .empty⟩

theorem checked2960 : row2960.check Seed.band06.val.rho (Seed.band06.val.signs[19]'(by decide +kernel)) 6 := by decide +kernel

def row2961 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3271459/5000000), (268961/156250), (16579293/10000000)⟩,
     ⟨(4271459/10000000), (9464961/10000000), (2024477/2000000)⟩],
    .empty⟩

theorem checked2961 : row2961.check Seed.band06.val.rho (Seed.band06.val.signs[19]'(by decide +kernel)) 7 := by decide +kernel

def row2962 : ProjectionRecord :=
  ⟨.defect,
    [⟨(816021/1250000), (17046949/10000000), (528997/312500)⟩,
     ⟨(4346669/10000000), (9273613/10000000), (10293357/10000000)⟩],
    .empty⟩

theorem checked2962 : row2962.check Seed.band06.val.rho (Seed.band06.val.signs[19]'(by decide +kernel)) 8 := by decide +kernel

def row2963 : ProjectionRecord :=
  ⟨.defect,
    [⟨(821531/1250000), (16838739/10000000), (4306179/2500000)⟩,
     ⟨(441713/1000000), (1136531/1250000), (10443707/10000000)⟩],
    .empty⟩

theorem checked2963 : row2963.check Seed.band06.val.rho (Seed.band06.val.signs[19]'(by decide +kernel)) 9 := by decide +kernel

def row2964 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6675711/10000000), (3323219/2000000), (4374071/2500000)⟩,
     ⟨(890243/2000000), (111441/125000), (10447969/10000000)⟩],
    .empty⟩

theorem checked2964 : row2964.check Seed.band06.val.rho (Seed.band06.val.signs[19]'(by decide +kernel)) 10 := by decide +kernel

def row2965 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3386111/5000000), (8189749/5000000), (17742049/10000000)⟩,
     ⟨(279977/625000), (2183319/2500000), (10434197/10000000)⟩],
    .empty⟩

theorem checked2965 : row2965.check Seed.band06.val.rho (Seed.band06.val.signs[19]'(by decide +kernel)) 11 := by decide +kernel

def row2966 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(6861091/10000000), (8064737/5000000), (8980769/5000000)⟩,
     ⟨(112573/250000), (8547337/10000000), (5201243/5000000)⟩],
    .empty⟩

theorem checked2966 : row2966.check Seed.band06.val.rho (Seed.band06.val.signs[19]'(by decide +kernel)) 12 := by decide +kernel

def row2967 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(3458793/5000000), (15866589/10000000), (1808361/1000000)⟩,
     ⟨(2238969/5000000), (8354179/10000000), (10180863/10000000)⟩],
    .empty⟩

theorem checked2967 : row2967.check Seed.band06.val.rho (Seed.band06.val.signs[19]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed211 : SignedCertificate Seed.band06.val.rho
    (Seed.band06.val.signs[19]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row2954, checked2954⟩
  | ⟨1, _⟩ => ⟨row2955, checked2955⟩
  | ⟨2, _⟩ => ⟨row2956, checked2956⟩
  | ⟨3, _⟩ => ⟨row2957, checked2957⟩
  | ⟨4, _⟩ => ⟨row2958, checked2958⟩
  | ⟨5, _⟩ => ⟨row2959, checked2959⟩
  | ⟨6, _⟩ => ⟨row2960, checked2960⟩
  | ⟨7, _⟩ => ⟨row2961, checked2961⟩
  | ⟨8, _⟩ => ⟨row2962, checked2962⟩
  | ⟨9, _⟩ => ⟨row2963, checked2963⟩
  | ⟨10, _⟩ => ⟨row2964, checked2964⟩
  | ⟨11, _⟩ => ⟨row2965, checked2965⟩
  | ⟨12, _⟩ => ⟨row2966, checked2966⟩
  | ⟨13, _⟩ => ⟨row2967, checked2967⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Seventeen.Projection
