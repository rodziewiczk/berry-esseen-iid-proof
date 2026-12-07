module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1988 : ProjectionRecord :=
  ⟨.defect,
    [⟨(416411/1000000), (3135141/2000000), (15363623/10000000)⟩],
    .empty⟩

theorem checked1988 : row1988.check Seed.band04.val.rho (Seed.band04.val.signs[14]'(by decide +kernel)) 0 := by decide +kernel

def row1989 : ProjectionRecord :=
  ⟨.defect,
    [⟨(64531/156250), (3094311/2000000), (15493369/10000000)⟩],
    .empty⟩

theorem checked1989 : row1989.check Seed.band04.val.rho (Seed.band04.val.signs[14]'(by decide +kernel)) 1 := by decide +kernel

def row1990 : ProjectionRecord :=
  ⟨.defect,
    [⟨(416323/1000000), (15137697/10000000), (7800721/5000000)⟩],
    .empty⟩

theorem checked1990 : row1990.check Seed.band04.val.rho (Seed.band04.val.signs[14]'(by decide +kernel)) 2 := by decide +kernel

def row1991 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4216527/10000000), (14827237/10000000), (7856767/5000000)⟩],
    .empty⟩

theorem checked1991 : row1991.check Seed.band04.val.rho (Seed.band04.val.signs[14]'(by decide +kernel)) 3 := by decide +kernel

def row1992 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2123103/5000000), (14488281/10000000), (15778837/10000000)⟩],
    .empty⟩

theorem checked1992 : row1992.check Seed.band04.val.rho (Seed.band04.val.signs[14]'(by decide +kernel)) 4 := by decide +kernel

def row1993 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2135653/5000000), (2829441/2000000), (15823409/10000000)⟩],
    .empty⟩

theorem checked1993 : row1993.check Seed.band04.val.rho (Seed.band04.val.signs[14]'(by decide +kernel)) 5 := by decide +kernel

def row1994 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4291553/10000000), (13804313/10000000), (7923817/5000000)⟩],
    .empty⟩

theorem checked1994 : row1994.check Seed.band04.val.rho (Seed.band04.val.signs[14]'(by decide +kernel)) 6 := by decide +kernel

def row1995 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4287357/10000000), (13433447/10000000), (247303/156250)⟩],
    .empty⟩

theorem checked1995 : row1995.check Seed.band04.val.rho (Seed.band04.val.signs[14]'(by decide +kernel)) 7 := by decide +kernel

def row1996 : ProjectionRecord :=
  ⟨.defect,
    [⟨(268579/625000), (13087751/10000000), (15812359/10000000)⟩],
    .empty⟩

theorem checked1996 : row1996.check Seed.band04.val.rho (Seed.band04.val.signs[14]'(by decide +kernel)) 8 := by decide +kernel

def row1997 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4313743/10000000), (12765391/10000000), (9871/6250)⟩],
    .empty⟩

theorem checked1997 : row1997.check Seed.band04.val.rho (Seed.band04.val.signs[14]'(by decide +kernel)) 9 := by decide +kernel

def row1998 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4365121/10000000), (100567/80000), (15914763/10000000)⟩],
    .empty⟩

theorem checked1998 : row1998.check Seed.band04.val.rho (Seed.band04.val.signs[14]'(by decide +kernel)) 10 := by decide +kernel

def row1999 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1098839/2500000), (772703/625000), (16024081/10000000)⟩],
    .empty⟩

theorem checked1999 : row1999.check Seed.band04.val.rho (Seed.band04.val.signs[14]'(by decide +kernel)) 11 := by decide +kernel

def row2000 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4439573/10000000), (3043467/2500000), (16138119/10000000)⟩],
    .empty⟩

theorem checked2000 : row2000.check Seed.band04.val.rho (Seed.band04.val.signs[14]'(by decide +kernel)) 12 := by decide +kernel

def row2001 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2200813/5000000), (373047/312500), (16031269/10000000)⟩],
    .empty⟩

theorem checked2001 : row2001.check Seed.band04.val.rho (Seed.band04.val.signs[14]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed142 : SignedCertificate Seed.band04.val.rho
    (Seed.band04.val.signs[14]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row1988, checked1988⟩
  | ⟨1, _⟩ => ⟨row1989, checked1989⟩
  | ⟨2, _⟩ => ⟨row1990, checked1990⟩
  | ⟨3, _⟩ => ⟨row1991, checked1991⟩
  | ⟨4, _⟩ => ⟨row1992, checked1992⟩
  | ⟨5, _⟩ => ⟨row1993, checked1993⟩
  | ⟨6, _⟩ => ⟨row1994, checked1994⟩
  | ⟨7, _⟩ => ⟨row1995, checked1995⟩
  | ⟨8, _⟩ => ⟨row1996, checked1996⟩
  | ⟨9, _⟩ => ⟨row1997, checked1997⟩
  | ⟨10, _⟩ => ⟨row1998, checked1998⟩
  | ⟨11, _⟩ => ⟨row1999, checked1999⟩
  | ⟨12, _⟩ => ⟨row2000, checked2000⟩
  | ⟨13, _⟩ => ⟨row2001, checked2001⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Eighteen.Projection
