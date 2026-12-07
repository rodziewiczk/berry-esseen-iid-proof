module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row924 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1883699/2500000), (14219819/10000000), (11868343/5000000)⟩],
    .empty⟩

theorem checked924 : row924.check Seed.band02.val.rho (Seed.band02.val.signs[2]'(by decide +kernel)) 0 := by decide +kernel

def row925 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7515639/10000000), (7086737/5000000), (5918837/2500000)⟩],
    .empty⟩

theorem checked925 : row925.check Seed.band02.val.rho (Seed.band02.val.signs[2]'(by decide +kernel)) 1 := by decide +kernel

def row926 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7515161/10000000), (2822047/2000000), (184633/78125)⟩],
    .empty⟩

theorem checked926 : row926.check Seed.band02.val.rho (Seed.band02.val.signs[2]'(by decide +kernel)) 2 := by decide +kernel

def row927 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1502809/2000000), (7006521/5000000), (11794507/5000000)⟩],
    .empty⟩

theorem checked927 : row927.check Seed.band02.val.rho (Seed.band02.val.signs[2]'(by decide +kernel)) 3 := by decide +kernel

def row928 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3756147/5000000), (13915997/10000000), (4708667/2000000)⟩],
    .empty⟩

theorem checked928 : row928.check Seed.band02.val.rho (Seed.band02.val.signs[2]'(by decide +kernel)) 4 := by decide +kernel

def row929 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1871017/2500000), (3446889/2500000), (11734251/5000000)⟩],
    .empty⟩

theorem checked929 : row929.check Seed.band02.val.rho (Seed.band02.val.signs[2]'(by decide +kernel)) 5 := by decide +kernel

def row930 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7481047/10000000), (13694919/10000000), (23419587/10000000)⟩],
    .empty⟩

theorem checked930 : row930.check Seed.band02.val.rho (Seed.band02.val.signs[2]'(by decide +kernel)) 6 := by decide +kernel

def row931 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1495479/2000000), (3400601/2500000), (4673811/2000000)⟩],
    .empty⟩

theorem checked931 : row931.check Seed.band02.val.rho (Seed.band02.val.signs[2]'(by decide +kernel)) 7 := by decide +kernel

def row932 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7473113/10000000), (105547/78125), (932677/400000)⟩],
    .empty⟩

theorem checked932 : row932.check Seed.band02.val.rho (Seed.band02.val.signs[2]'(by decide +kernel)) 8 := by decide +kernel

def row933 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3734101/5000000), (6708881/5000000), (11631607/5000000)⟩],
    .empty⟩

theorem checked933 : row933.check Seed.band02.val.rho (Seed.band02.val.signs[2]'(by decide +kernel)) 9 := by decide +kernel

def row934 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7443703/10000000), (2660581/2000000), (23187883/10000000)⟩],
    .empty⟩

theorem checked934 : row934.check Seed.band02.val.rho (Seed.band02.val.signs[2]'(by decide +kernel)) 10 := by decide +kernel

def row935 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1487509/2000000), (13210961/10000000), (23131093/10000000)⟩],
    .empty⟩

theorem checked935 : row935.check Seed.band02.val.rho (Seed.band02.val.signs[2]'(by decide +kernel)) 11 := by decide +kernel

def row936 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7398347/10000000), (13119169/10000000), (11486163/5000000)⟩],
    .empty⟩

theorem checked936 : row936.check Seed.band02.val.rho (Seed.band02.val.signs[2]'(by decide +kernel)) 12 := by decide +kernel

def row937 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7351643/10000000), (3256883/2500000), (22790233/10000000)⟩],
    .empty⟩

theorem checked937 : row937.check Seed.band02.val.rho (Seed.band02.val.signs[2]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed066 : SignedCertificate Seed.band02.val.rho
    (Seed.band02.val.signs[2]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row924, checked924⟩
  | ⟨1, _⟩ => ⟨row925, checked925⟩
  | ⟨2, _⟩ => ⟨row926, checked926⟩
  | ⟨3, _⟩ => ⟨row927, checked927⟩
  | ⟨4, _⟩ => ⟨row928, checked928⟩
  | ⟨5, _⟩ => ⟨row929, checked929⟩
  | ⟨6, _⟩ => ⟨row930, checked930⟩
  | ⟨7, _⟩ => ⟨row931, checked931⟩
  | ⟨8, _⟩ => ⟨row932, checked932⟩
  | ⟨9, _⟩ => ⟨row933, checked933⟩
  | ⟨10, _⟩ => ⟨row934, checked934⟩
  | ⟨11, _⟩ => ⟨row935, checked935⟩
  | ⟨12, _⟩ => ⟨row936, checked936⟩
  | ⟨13, _⟩ => ⟨row937, checked937⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Seventeen.Projection
