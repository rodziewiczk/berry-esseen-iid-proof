module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row994 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6107487/10000000), (14707569/10000000), (607531/312500)⟩],
    .empty⟩

theorem checked994 : row994.check Seed.band02.val.rho (Seed.band02.val.signs[7]'(by decide +kernel)) 0 := by decide +kernel

def row995 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6096451/10000000), (7284607/5000000), (1940501/1000000)⟩],
    .empty⟩

theorem checked995 : row995.check Seed.band02.val.rho (Seed.band02.val.signs[7]'(by decide +kernel)) 1 := by decide +kernel

def row996 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6106003/10000000), (14382413/10000000), (19388051/10000000)⟩],
    .empty⟩

theorem checked996 : row996.check Seed.band02.val.rho (Seed.band02.val.signs[7]'(by decide +kernel)) 2 := by decide +kernel

def row997 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3056873/5000000), (887237/625000), (4841293/2500000)⟩],
    .empty⟩

theorem checked997 : row997.check Seed.band02.val.rho (Seed.band02.val.signs[7]'(by decide +kernel)) 3 := by decide +kernel

def row998 : ProjectionRecord :=
  ⟨.defect,
    [⟨(305983/500000), (7004697/5000000), (1208529/625000)⟩],
    .empty⟩

theorem checked998 : row998.check Seed.band02.val.rho (Seed.band02.val.signs[7]'(by decide +kernel)) 4 := by decide +kernel

def row999 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6123727/10000000), (13823259/10000000), (19302017/10000000)⟩],
    .empty⟩

theorem checked999 : row999.check Seed.band02.val.rho (Seed.band02.val.signs[7]'(by decide +kernel)) 5 := by decide +kernel

def row1000 : ProjectionRecord :=
  ⟨.defect,
    [⟨(609479/1000000), (849921/625000), (19227827/10000000)⟩],
    .empty⟩

theorem checked1000 : row1000.check Seed.band02.val.rho (Seed.band02.val.signs[7]'(by decide +kernel)) 6 := by decide +kernel

def row1001 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6095127/10000000), (13413261/10000000), (19182293/10000000)⟩],
    .empty⟩

theorem checked1001 : row1001.check Seed.band02.val.rho (Seed.band02.val.signs[7]'(by decide +kernel)) 7 := by decide +kernel

def row1002 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6093587/10000000), (13228171/10000000), (19131287/10000000)⟩],
    .empty⟩

theorem checked1002 : row1002.check Seed.band02.val.rho (Seed.band02.val.signs[7]'(by decide +kernel)) 8 := by decide +kernel

def row1003 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3034107/5000000), (13016181/10000000), (4762761/2500000)⟩],
    .empty⟩

theorem checked1003 : row1003.check Seed.band02.val.rho (Seed.band02.val.signs[7]'(by decide +kernel)) 9 := by decide +kernel

def row1004 : ProjectionRecord :=
  ⟨.defect,
    [⟨(606291/1000000), (12838971/10000000), (18989437/10000000)⟩],
    .empty⟩

theorem checked1004 : row1004.check Seed.band02.val.rho (Seed.band02.val.signs[7]'(by decide +kernel)) 10 := by decide +kernel

def row1005 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6055727/10000000), (1266283/1000000), (18922629/10000000)⟩],
    .empty⟩

theorem checked1005 : row1005.check Seed.band02.val.rho (Seed.band02.val.signs[7]'(by decide +kernel)) 11 := by decide +kernel

def row1006 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1203403/2000000), (3112919/2500000), (18818661/10000000)⟩],
    .empty⟩

theorem checked1006 : row1006.check Seed.band02.val.rho (Seed.band02.val.signs[7]'(by decide +kernel)) 12 := by decide +kernel

def row1007 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(5954007/10000000), (12276431/10000000), (4643449/2500000)⟩],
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

end Sharp.Step16.Projection
