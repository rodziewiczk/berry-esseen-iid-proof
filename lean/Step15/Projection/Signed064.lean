module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row896 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2403587/2500000), (2816273/2000000), (1024921/400000)⟩],
    .empty⟩

theorem checked896 : row896.check Seed.band02.val.rho (Seed.band02.val.signs[0]'(by decide +kernel)) 0 := by decide +kernel

def row897 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2403027/2500000), (3517703/2500000), (25592843/10000000)⟩],
    .empty⟩

theorem checked897 : row897.check Seed.band02.val.rho (Seed.band02.val.signs[0]'(by decide +kernel)) 1 := by decide +kernel

def row898 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1921931/2000000), (7029903/5000000), (25562207/10000000)⟩],
    .empty⟩

theorem checked898 : row898.check Seed.band02.val.rho (Seed.band02.val.signs[0]'(by decide +kernel)) 2 := by decide +kernel

def row899 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9582207/10000000), (7011471/5000000), (25508759/10000000)⟩],
    .empty⟩

theorem checked899 : row899.check Seed.band02.val.rho (Seed.band02.val.signs[0]'(by decide +kernel)) 3 := by decide +kernel

def row900 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9579329/10000000), (14011071/10000000), (636931/250000)⟩],
    .empty⟩

theorem checked900 : row900.check Seed.band02.val.rho (Seed.band02.val.signs[0]'(by decide +kernel)) 4 := by decide +kernel

def row901 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4788119/5000000), (13973863/10000000), (12722637/5000000)⟩],
    .empty⟩

theorem checked901 : row901.check Seed.band02.val.rho (Seed.band02.val.signs[0]'(by decide +kernel)) 5 := by decide +kernel

def row902 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1196617/1250000), (6963471/5000000), (198538/78125)⟩],
    .empty⟩

theorem checked902 : row902.check Seed.band02.val.rho (Seed.band02.val.signs[0]'(by decide +kernel)) 6 := by decide +kernel

def row903 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4784711/5000000), (13880059/10000000), (6345003/2500000)⟩],
    .empty⟩

theorem checked903 : row903.check Seed.band02.val.rho (Seed.band02.val.signs[0]'(by decide +kernel)) 7 := by decide +kernel

def row904 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9565699/10000000), (3458303/2500000), (12673361/5000000)⟩],
    .empty⟩

theorem checked904 : row904.check Seed.band02.val.rho (Seed.band02.val.signs[0]'(by decide +kernel)) 8 := by decide +kernel

def row905 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1908333/2000000), (3446601/2500000), (12630013/5000000)⟩],
    .empty⟩

theorem checked905 : row905.check Seed.band02.val.rho (Seed.band02.val.signs[0]'(by decide +kernel)) 9 := by decide +kernel

def row906 : ProjectionRecord :=
  ⟨.defect,
    [⟨(190287/200000), (6869817/5000000), (5032943/2000000)⟩],
    .empty⟩

theorem checked906 : row906.check Seed.band02.val.rho (Seed.band02.val.signs[0]'(by decide +kernel)) 10 := by decide +kernel

def row907 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9462291/10000000), (2733567/2000000), (12523399/5000000)⟩],
    .empty⟩

theorem checked907 : row907.check Seed.band02.val.rho (Seed.band02.val.signs[0]'(by decide +kernel)) 11 := by decide +kernel

def row908 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9434603/10000000), (3405291/2500000), (998021/400000)⟩],
    .empty⟩

theorem checked908 : row908.check Seed.band02.val.rho (Seed.band02.val.signs[0]'(by decide +kernel)) 12 := by decide +kernel

def row909 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1881347/2000000), (2714907/2000000), (6213447/2500000)⟩],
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

end Sharp.Step15.Projection
