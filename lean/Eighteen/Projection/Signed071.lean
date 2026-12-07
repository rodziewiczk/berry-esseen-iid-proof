module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row994 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1318001/2500000), (1449419/1000000), (9622671/5000000)⟩],
    .empty⟩

theorem checked994 : row994.check Seed.band02.val.rho (Seed.band02.val.signs[7]'(by decide +kernel)) 0 := by decide +kernel

def row995 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5264527/10000000), (14359311/10000000), (1921301/1000000)⟩],
    .empty⟩

theorem checked995 : row995.check Seed.band02.val.rho (Seed.band02.val.signs[7]'(by decide +kernel)) 1 := by decide +kernel

def row996 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1318243/2500000), (14172873/10000000), (19196991/10000000)⟩],
    .empty⟩

theorem checked996 : row996.check Seed.band02.val.rho (Seed.band02.val.signs[7]'(by decide +kernel)) 2 := by decide +kernel

def row997 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2639907/5000000), (699331/500000), (19175023/10000000)⟩],
    .empty⟩

theorem checked997 : row997.check Seed.band02.val.rho (Seed.band02.val.signs[7]'(by decide +kernel)) 3 := by decide +kernel

def row998 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1057007/2000000), (2760119/2000000), (9573599/5000000)⟩],
    .empty⟩

theorem checked998 : row998.check Seed.band02.val.rho (Seed.band02.val.signs[7]'(by decide +kernel)) 4 := by decide +kernel

def row999 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5288621/10000000), (6807419/5000000), (9556803/5000000)⟩],
    .empty⟩

theorem checked999 : row999.check Seed.band02.val.rho (Seed.band02.val.signs[7]'(by decide +kernel)) 5 := by decide +kernel

def row1000 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5266589/10000000), (13395301/10000000), (19044409/10000000)⟩],
    .empty⟩

theorem checked1000 : row1000.check Seed.band02.val.rho (Seed.band02.val.signs[7]'(by decide +kernel)) 6 := by decide +kernel

def row1001 : ProjectionRecord :=
  ⟨.defect,
    [⟨(526687/1000000), (6605107/5000000), (18999661/10000000)⟩],
    .empty⟩

theorem checked1001 : row1001.check Seed.band02.val.rho (Seed.band02.val.signs[7]'(by decide +kernel)) 7 := by decide +kernel

def row1002 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5265489/10000000), (6512761/5000000), (3789883/2000000)⟩],
    .empty⟩

theorem checked1002 : row1002.check Seed.band02.val.rho (Seed.band02.val.signs[7]'(by decide +kernel)) 8 := by decide +kernel

def row1003 : ProjectionRecord :=
  ⟨.defect,
    [⟨(655657/1250000), (6412253/5000000), (3774493/2000000)⟩],
    .empty⟩

theorem checked1003 : row1003.check Seed.band02.val.rho (Seed.band02.val.signs[7]'(by decide +kernel)) 9 := by decide +kernel

def row1004 : ProjectionRecord :=
  ⟨.defect,
    [⟨(163767/312500), (12648393/10000000), (470289/250000)⟩],
    .empty⟩

theorem checked1004 : row1004.check Seed.band02.val.rho (Seed.band02.val.signs[7]'(by decide +kernel)) 10 := by decide +kernel

def row1005 : ProjectionRecord :=
  ⟨.defect,
    [⟨(654271/1250000), (1247267/1000000), (18745429/10000000)⟩],
    .empty⟩

theorem checked1005 : row1005.check Seed.band02.val.rho (Seed.band02.val.signs[7]'(by decide +kernel)) 11 := by decide +kernel

def row1006 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2601697/5000000), (12266299/10000000), (18646143/10000000)⟩],
    .empty⟩

theorem checked1006 : row1006.check Seed.band02.val.rho (Seed.band02.val.signs[7]'(by decide +kernel)) 12 := by decide +kernel

def row1007 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5147601/10000000), (1209149/1000000), (736049/400000)⟩],
    .empty⟩

theorem checked1007 : row1007.check Seed.band02.val.rho (Seed.band02.val.signs[7]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed071 : SignedCertificate Seed.band02.val.rho
    (Seed.band02.val.signs[7]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row994, checked994⟩
  | ⟨1, _⟩ => ⟨row995, checked995⟩
  | ⟨2, _⟩ => ⟨row996, checked996⟩
  | ⟨3, _⟩ => ⟨row997, checked997⟩
  | ⟨4, _⟩ => ⟨row998, checked998⟩
  | ⟨5, _⟩ => ⟨row999, checked999⟩
  | ⟨6, _⟩ => ⟨row1000, checked1000⟩
  | ⟨7, _⟩ => ⟨row1001, checked1001⟩
  | ⟨8, _⟩ => ⟨row1002, checked1002⟩
  | ⟨9, _⟩ => ⟨row1003, checked1003⟩
  | ⟨10, _⟩ => ⟨row1004, checked1004⟩
  | ⟨11, _⟩ => ⟨row1005, checked1005⟩
  | ⟨12, _⟩ => ⟨row1006, checked1006⟩
  | ⟨13, _⟩ => ⟨row1007, checked1007⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Eighteen.Projection
