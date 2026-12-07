module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1988 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4948527/10000000), (8031389/5000000), (7859311/5000000)⟩],
    .empty⟩

theorem checked1988 : row1988.check Seed.band04.val.rho (Seed.band04.val.signs[14]'(by decide +kernel)) 0 := by decide +kernel

def row1989 : ProjectionRecord :=
  ⟨.defect,
    [⟨(981033/2000000), (15839497/10000000), (396191/250000)⟩],
    .empty⟩

theorem checked1989 : row1989.check Seed.band04.val.rho (Seed.band04.val.signs[14]'(by decide +kernel)) 1 := by decide +kernel

def row1990 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4938279/10000000), (15495637/10000000), (15955797/10000000)⟩],
    .empty⟩

theorem checked1990 : row1990.check Seed.band04.val.rho (Seed.band04.val.signs[14]'(by decide +kernel)) 2 := by decide +kernel

def row1991 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4978219/10000000), (15149731/10000000), (4010837/2500000)⟩],
    .empty⟩

theorem checked1991 : row1991.check Seed.band04.val.rho (Seed.band04.val.signs[14]'(by decide +kernel)) 3 := by decide +kernel

def row1992 : ProjectionRecord :=
  ⟨.defect,
    [⟨(313347/625000), (7401029/5000000), (16110593/10000000)⟩],
    .empty⟩

theorem checked1992 : row1992.check Seed.band04.val.rho (Seed.band04.val.signs[14]'(by decide +kernel)) 4 := by decide +kernel

def row1993 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2521957/5000000), (14452899/10000000), (1615787/1000000)⟩],
    .empty⟩

theorem checked1993 : row1993.check Seed.band04.val.rho (Seed.band04.val.signs[14]'(by decide +kernel)) 5 := by decide +kernel

def row1994 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1013799/2000000), (2820507/2000000), (4046387/2500000)⟩],
    .empty⟩

theorem checked1994 : row1994.check Seed.band04.val.rho (Seed.band04.val.signs[14]'(by decide +kernel)) 6 := by decide +kernel

def row1995 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2544267/5000000), (13751253/10000000), (809701/500000)⟩],
    .empty⟩

theorem checked1995 : row1995.check Seed.band04.val.rho (Seed.band04.val.signs[14]'(by decide +kernel)) 7 := by decide +kernel

def row1996 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5102317/10000000), (6699671/5000000), (16183701/10000000)⟩],
    .empty⟩

theorem checked1996 : row1996.check Seed.band04.val.rho (Seed.band04.val.signs[14]'(by decide +kernel)) 8 := by decide +kernel

def row1997 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5123801/10000000), (6535279/5000000), (3234023/2000000)⟩],
    .empty⟩

theorem checked1997 : row1997.check Seed.band04.val.rho (Seed.band04.val.signs[14]'(by decide +kernel)) 9 := by decide +kernel

def row1998 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1032107/2000000), (12833491/10000000), (1017009/625000)⟩],
    .empty⟩

theorem checked1998 : row1998.check Seed.band04.val.rho (Seed.band04.val.signs[14]'(by decide +kernel)) 10 := by decide +kernel

def row1999 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5220197/10000000), (790313/625000), (16414229/10000000)⟩],
    .empty⟩

theorem checked1999 : row1999.check Seed.band04.val.rho (Seed.band04.val.signs[14]'(by decide +kernel)) 11 := by decide +kernel

def row2000 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(5249579/10000000), (2484703/2000000), (1651183/1000000)⟩],
    .empty⟩

theorem checked2000 : row2000.check Seed.band04.val.rho (Seed.band04.val.signs[14]'(by decide +kernel)) 12 := by decide +kernel

def row2001 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(209867/400000), (12223891/10000000), (1646167/1000000)⟩],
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

end Sharp.Step16.Projection
