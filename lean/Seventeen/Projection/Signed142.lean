module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1988 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4490227/10000000), (630539/400000), (15466059/10000000)⟩],
    .empty⟩

theorem checked1988 : row1988.check Seed.band04.val.rho (Seed.band04.val.signs[14]'(by decide +kernel)) 0 := by decide +kernel

def row1989 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4459979/10000000), (15582581/10000000), (7803257/5000000)⟩],
    .empty⟩

theorem checked1989 : row1989.check Seed.band04.val.rho (Seed.band04.val.signs[14]'(by decide +kernel)) 1 := by decide +kernel

def row1990 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4498449/10000000), (3049801/2000000), (122858/78125)⟩],
    .empty⟩

theorem checked1990 : row1990.check Seed.band04.val.rho (Seed.band04.val.signs[14]'(by decide +kernel)) 2 := by decide +kernel

def row1991 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4559781/10000000), (14940261/10000000), (990687/625000)⟩],
    .empty⟩

theorem checked1991 : row1991.check Seed.band04.val.rho (Seed.band04.val.signs[14]'(by decide +kernel)) 3 := by decide +kernel

def row1992 : ProjectionRecord :=
  ⟨.defect,
    [⟨(919013/2000000), (7300837/5000000), (7964233/5000000)⟩],
    .empty⟩

theorem checked1992 : row1992.check Seed.band04.val.rho (Seed.band04.val.signs[14]'(by decide +kernel)) 4 := by decide +kernel

def row1993 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2312879/5000000), (891313/625000), (399641/250000)⟩],
    .empty⟩

theorem checked1993 : row1993.check Seed.band04.val.rho (Seed.band04.val.signs[14]'(by decide +kernel)) 5 := by decide +kernel

def row1994 : ProjectionRecord :=
  ⟨.defect,
    [⟨(930269/2000000), (2783707/2000000), (16022183/10000000)⟩],
    .empty⟩

theorem checked1994 : row1994.check Seed.band04.val.rho (Seed.band04.val.signs[14]'(by decide +kernel)) 6 := by decide +kernel

def row1995 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1167757/2500000), (542979/400000), (125287/78125)⟩],
    .empty⟩

theorem checked1995 : row1995.check Seed.band04.val.rho (Seed.band04.val.signs[14]'(by decide +kernel)) 7 := by decide +kernel

def row1996 : ProjectionRecord :=
  ⟨.defect,
    [⟨(585663/1250000), (3307313/2500000), (801609/500000)⟩],
    .empty⟩

theorem checked1996 : row1996.check Seed.band04.val.rho (Seed.band04.val.signs[14]'(by decide +kernel)) 8 := by decide +kernel

def row1997 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4684927/10000000), (12878791/10000000), (15998739/10000000)⟩],
    .empty⟩

theorem checked1997 : row1997.check Seed.band04.val.rho (Seed.band04.val.signs[14]'(by decide +kernel)) 9 := by decide +kernel

def row1998 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1185971/2500000), (99067/78125), (16132437/10000000)⟩],
    .empty⟩

theorem checked1998 : row1998.check Seed.band04.val.rho (Seed.band04.val.signs[14]'(by decide +kernel)) 10 := by decide +kernel

def row1999 : ProjectionRecord :=
  ⟨.defect,
    [⟨(192041/400000), (12499021/10000000), (16278929/10000000)⟩],
    .empty⟩

theorem checked1999 : row1999.check Seed.band04.val.rho (Seed.band04.val.signs[14]'(by decide +kernel)) 11 := by decide +kernel

def row2000 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1207801/2500000), (12283359/10000000), (4095543/2500000)⟩],
    .empty⟩

theorem checked2000 : row2000.check Seed.band04.val.rho (Seed.band04.val.signs[14]'(by decide +kernel)) 12 := by decide +kernel

def row2001 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(150877/312500), (302193/250000), (16330529/10000000)⟩],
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

end Sharp.Seventeen.Projection
