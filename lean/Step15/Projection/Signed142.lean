module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1988 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2713869/5000000), (4056533/2500000), (1588339/1000000)⟩],
    .empty⟩

theorem checked1988 : row1988.check Seed.band04.val.rho (Seed.band04.val.signs[14]'(by decide +kernel)) 0 := by decide +kernel

def row1989 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5381381/10000000), (3200469/2000000), (8005227/5000000)⟩],
    .empty⟩

theorem checked1989 : row1989.check Seed.band04.val.rho (Seed.band04.val.signs[14]'(by decide +kernel)) 1 := by decide +kernel

def row1990 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1353929/2500000), (7829249/5000000), (2014593/1250000)⟩],
    .empty⟩

theorem checked1990 : row1990.check Seed.band04.val.rho (Seed.band04.val.signs[14]'(by decide +kernel)) 2 := by decide +kernel

def row1991 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2729169/5000000), (7656317/5000000), (3240503/2000000)⟩],
    .empty⟩

theorem checked1991 : row1991.check Seed.band04.val.rho (Seed.band04.val.signs[14]'(by decide +kernel)) 3 := by decide +kernel

def row1992 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5496041/10000000), (3741257/2500000), (16268071/10000000)⟩],
    .empty⟩

theorem checked1992 : row1992.check Seed.band04.val.rho (Seed.band04.val.signs[14]'(by decide +kernel)) 4 := by decide +kernel

def row1993 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5528433/10000000), (7307979/5000000), (13051/8000)⟩],
    .empty⟩

theorem checked1993 : row1993.check Seed.band04.val.rho (Seed.band04.val.signs[14]'(by decide +kernel)) 5 := by decide +kernel

def row1994 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2777591/5000000), (2853141/2000000), (204249/125000)⟩],
    .empty⟩

theorem checked1994 : row1994.check Seed.band04.val.rho (Seed.band04.val.signs[14]'(by decide +kernel)) 6 := by decide +kernel

def row1995 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5576007/10000000), (278291/200000), (653879/400000)⟩],
    .empty⟩

theorem checked1995 : row1995.check Seed.band04.val.rho (Seed.band04.val.signs[14]'(by decide +kernel)) 7 := by decide +kernel

def row1996 : ProjectionRecord :=
  ⟨.defect,
    [⟨(139767/250000), (678139/500000), (16335329/10000000)⟩],
    .empty⟩

theorem checked1996 : row1996.check Seed.band04.val.rho (Seed.band04.val.signs[14]'(by decide +kernel)) 8 := by decide +kernel

def row1997 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2806833/5000000), (2646797/2000000), (8160211/5000000)⟩],
    .empty⟩

theorem checked1997 : row1997.check Seed.band04.val.rho (Seed.band04.val.signs[14]'(by decide +kernel)) 9 := by decide +kernel

def row1998 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2825511/5000000), (12995451/10000000), (16419807/10000000)⟩,
     ⟨(326967/1000000), (3471501/5000000), (1835027/2000000)⟩],
    .empty⟩

theorem checked1998 : row1998.check Seed.band04.val.rho (Seed.band04.val.signs[14]'(by decide +kernel)) 10 := by decide +kernel

def row1999 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5714933/10000000), (1280217/1000000), (4140303/2500000)⟩,
     ⟨(3295543/10000000), (680061/1000000), (2294693/2500000)⟩],
    .empty⟩

theorem checked1999 : row1999.check Seed.band04.val.rho (Seed.band04.val.signs[14]'(by decide +kernel)) 11 := by decide +kernel

def row2000 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(2872217/5000000), (125783/100000), (16656479/10000000)⟩],
    .empty⟩

theorem checked2000 : row2000.check Seed.band04.val.rho (Seed.band04.val.signs[14]'(by decide +kernel)) 12 := by decide +kernel

def row2001 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(114829/200000), (12379119/10000000), (415161/250000)⟩],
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

end Sharp.Step15.Projection
