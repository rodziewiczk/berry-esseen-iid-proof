module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row994 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6641641/10000000), (14849987/10000000), (19571651/10000000)⟩],
    .empty⟩

theorem checked994 : row994.check Seed.band02.val.rho (Seed.band02.val.signs[7]'(by decide +kernel)) 0 := by decide +kernel

def row995 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6628031/10000000), (2941883/2000000), (9766659/5000000)⟩],
    .empty⟩

theorem checked995 : row995.check Seed.band02.val.rho (Seed.band02.val.signs[7]'(by decide +kernel)) 1 := by decide +kernel

def row996 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6638253/10000000), (7261191/5000000), (19515743/10000000)⟩],
    .empty⟩

theorem checked996 : row996.check Seed.band02.val.rho (Seed.band02.val.signs[7]'(by decide +kernel)) 2 := by decide +kernel

def row997 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6646543/10000000), (1791941/1250000), (19492267/10000000)⟩],
    .empty⟩

theorem checked997 : row997.check Seed.band02.val.rho (Seed.band02.val.signs[7]'(by decide +kernel)) 3 := by decide +kernel

def row998 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3326439/5000000), (14148893/10000000), (973149/500000)⟩],
    .empty⟩

theorem checked998 : row998.check Seed.band02.val.rho (Seed.band02.val.signs[7]'(by decide +kernel)) 4 := by decide +kernel

def row999 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6657239/10000000), (13962517/10000000), (9713987/5000000)⟩],
    .empty⟩

theorem checked999 : row999.check Seed.band02.val.rho (Seed.band02.val.signs[7]'(by decide +kernel)) 5 := by decide +kernel

def row1000 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6623559/10000000), (6867467/5000000), (9675337/5000000)⟩],
    .empty⟩

theorem checked1000 : row1000.check Seed.band02.val.rho (Seed.band02.val.signs[7]'(by decide +kernel)) 6 := by decide +kernel

def row1001 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1655983/2500000), (13549213/10000000), (154437/80000)⟩],
    .empty⟩

theorem checked1001 : row1001.check Seed.band02.val.rho (Seed.band02.val.signs[7]'(by decide +kernel)) 7 := by decide +kernel

def row1002 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3311149/5000000), (13363873/10000000), (19253123/10000000)⟩,
     ⟨(1150529/2500000), (4162001/5000000), (11581797/10000000)⟩],
    .empty⟩

theorem checked1002 : row1002.check Seed.band02.val.rho (Seed.band02.val.signs[7]'(by decide +kernel)) 8 := by decide +kernel

def row1003 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6593401/10000000), (102733/78125), (9585381/5000000)⟩,
     ⟨(71739/156250), (513131/625000), (11540651/10000000)⟩],
    .empty⟩

theorem checked1003 : row1003.check Seed.band02.val.rho (Seed.band02.val.signs[7]'(by decide +kernel)) 9 := by decide +kernel

def row1004 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6587743/10000000), (6483399/5000000), (9554349/5000000)⟩,
     ⟨(572587/1250000), (8098589/10000000), (2875457/2500000)⟩],
    .empty⟩

theorem checked1004 : row1004.check Seed.band02.val.rho (Seed.band02.val.signs[7]'(by decide +kernel)) 10 := by decide +kernel

def row1005 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3290037/5000000), (6395197/5000000), (380829/200000)⟩,
     ⟨(4569107/10000000), (159739/200000), (5729791/5000000)⟩],
    .empty⟩

theorem checked1005 : row1005.check Seed.band02.val.rho (Seed.band02.val.signs[7]'(by decide +kernel)) 11 := by decide +kernel

def row1006 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6535993/10000000), (12576283/10000000), (3786911/2000000)⟩,
     ⟨(4553791/10000000), (1967721/2500000), (1425609/1250000)⟩],
    .empty⟩

theorem checked1006 : row1006.check Seed.band02.val.rho (Seed.band02.val.signs[7]'(by decide +kernel)) 12 := by decide +kernel

def row1007 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1617157/2500000), (2480153/2000000), (934487/500000)⟩,
     ⟨(4511043/10000000), (1550303/2000000), (11235403/10000000)⟩],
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

end Sharp.Step15.Projection
