module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row994 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1131407/2000000), (1823843/1250000), (19333867/10000000)⟩],
    .empty⟩

theorem checked994 : row994.check Seed.band02.val.rho (Seed.band02.val.signs[7]'(by decide +kernel)) 0 := by decide +kernel

def row995 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1129599/2000000), (14454267/10000000), (19299863/10000000)⟩],
    .empty⟩

theorem checked995 : row995.check Seed.band02.val.rho (Seed.band02.val.signs[7]'(by decide +kernel)) 1 := by decide +kernel

def row996 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5656959/10000000), (14267661/10000000), (2410427/1250000)⟩],
    .empty⟩

theorem checked996 : row996.check Seed.band02.val.rho (Seed.band02.val.signs[7]'(by decide +kernel)) 2 := by decide +kernel

def row997 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5664223/10000000), (14081239/10000000), (19261033/10000000)⟩],
    .empty⟩

theorem checked997 : row997.check Seed.band02.val.rho (Seed.band02.val.signs[7]'(by decide +kernel)) 3 := by decide +kernel

def row998 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5669769/10000000), (13895041/10000000), (3846561/2000000)⟩],
    .empty⟩

theorem checked998 : row998.check Seed.band02.val.rho (Seed.band02.val.signs[7]'(by decide +kernel)) 4 := by decide +kernel

def row999 : ProjectionRecord :=
  ⟨.defect,
    [⟨(283679/500000), (13709109/10000000), (2399853/1250000)⟩],
    .empty⟩

theorem checked999 : row999.check Seed.band02.val.rho (Seed.band02.val.signs[7]'(by decide +kernel)) 5 := by decide +kernel

def row1000 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5648453/10000000), (842953/625000), (19127311/10000000)⟩],
    .empty⟩

theorem checked1000 : row1000.check Seed.band02.val.rho (Seed.band02.val.signs[7]'(by decide +kernel)) 6 := by decide +kernel

def row1001 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5648759/10000000), (13301981/10000000), (4770551/2500000)⟩],
    .empty⟩

theorem checked1001 : row1001.check Seed.band02.val.rho (Seed.band02.val.signs[7]'(by decide +kernel)) 7 := by decide +kernel

def row1002 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2823651/5000000), (2623421/2000000), (4757903/2500000)⟩],
    .empty⟩

theorem checked1002 : row1002.check Seed.band02.val.rho (Seed.band02.val.signs[7]'(by decide +kernel)) 8 := by decide +kernel

def row1003 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2812381/5000000), (12910773/10000000), (296143/156250)⟩],
    .empty⟩

theorem checked1003 : row1003.check Seed.band02.val.rho (Seed.band02.val.signs[7]'(by decide +kernel)) 9 := by decide +kernel

def row1004 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5619771/10000000), (12734471/10000000), (18891927/10000000)⟩],
    .empty⟩

theorem checked1004 : row1004.check Seed.band02.val.rho (Seed.band02.val.signs[7]'(by decide +kernel)) 10 := by decide +kernel

def row1005 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1122603/2000000), (6279277/5000000), (9412743/5000000)⟩],
    .empty⟩

theorem checked1005 : row1005.check Seed.band02.val.rho (Seed.band02.val.signs[7]'(by decide +kernel)) 11 := by decide +kernel

def row1006 : ProjectionRecord :=
  ⟨.defect,
    [⟨(278933/500000), (308749/250000), (292563/156250)⟩],
    .empty⟩

theorem checked1006 : row1006.check Seed.band02.val.rho (Seed.band02.val.signs[7]'(by decide +kernel)) 12 := by decide +kernel

def row1007 : ProjectionRecord :=
  ⟨.defect,
    [⟨(137987/250000), (3043737/2500000), (9239567/5000000)⟩],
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

end Sharp.Seventeen.Projection
