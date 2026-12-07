module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2002 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2518757/5000000), (3936477/2500000), (3640117/2500000)⟩],
    .empty⟩

theorem checked2002 : row2002.check Seed.band04.val.rho (Seed.band04.val.signs[15]'(by decide +kernel)) 0 := by decide +kernel

def row2003 : ProjectionRecord :=
  ⟨.defect,
    [⟨(63181/125000), (15745037/10000000), (2942767/2000000)⟩],
    .empty⟩

theorem checked2003 : row2003.check Seed.band04.val.rho (Seed.band04.val.signs[15]'(by decide +kernel)) 1 := by decide +kernel

def row2004 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4971999/10000000), (7703273/5000000), (92793/62500)⟩],
    .empty⟩

theorem checked2004 : row2004.check Seed.band04.val.rho (Seed.band04.val.signs[15]'(by decide +kernel)) 2 := by decide +kernel

def row2005 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2458347/5000000), (3019333/2000000), (1873883/1250000)⟩],
    .empty⟩

theorem checked2005 : row2005.check Seed.band04.val.rho (Seed.band04.val.signs[15]'(by decide +kernel)) 3 := by decide +kernel

def row2006 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2456463/5000000), (14753309/10000000), (15083569/10000000)⟩],
    .empty⟩

theorem checked2006 : row2006.check Seed.band04.val.rho (Seed.band04.val.signs[15]'(by decide +kernel)) 4 := by decide +kernel

def row2007 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4947187/10000000), (14407911/10000000), (15156317/10000000)⟩],
    .empty⟩

theorem checked2007 : row2007.check Seed.band04.val.rho (Seed.band04.val.signs[15]'(by decide +kernel)) 5 := by decide +kernel

def row2008 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1244141/2500000), (351519/250000), (15209589/10000000)⟩],
    .empty⟩

theorem checked2008 : row2008.check Seed.band04.val.rho (Seed.band04.val.signs[15]'(by decide +kernel)) 6 := by decide +kernel

def row2009 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5000729/10000000), (1371469/1000000), (762187/500000)⟩],
    .empty⟩

theorem checked2009 : row2009.check Seed.band04.val.rho (Seed.band04.val.signs[15]'(by decide +kernel)) 7 := by decide +kernel

def row2010 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5061687/10000000), (537907/400000), (7669987/5000000)⟩],
    .empty⟩

theorem checked2010 : row2010.check Seed.band04.val.rho (Seed.band04.val.signs[15]'(by decide +kernel)) 8 := by decide +kernel

def row2011 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2570319/5000000), (13269657/10000000), (15537649/10000000)⟩],
    .empty⟩

theorem checked2011 : row2011.check Seed.band04.val.rho (Seed.band04.val.signs[15]'(by decide +kernel)) 9 := by decide +kernel

def row2012 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5214561/10000000), (13083299/10000000), (1964679/1250000)⟩,
     ⟨(2927861/10000000), (335173/500000), (430793/500000)⟩],
    .empty⟩

theorem checked2012 : row2012.check Seed.band04.val.rho (Seed.band04.val.signs[15]'(by decide +kernel)) 10 := by decide +kernel

def row2013 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5254781/10000000), (12856909/10000000), (3169989/2000000)⟩,
     ⟨(2955181/10000000), (1312231/2000000), (2156977/2500000)⟩],
    .empty⟩

theorem checked2013 : row2013.check Seed.band04.val.rho (Seed.band04.val.signs[15]'(by decide +kernel)) 11 := by decide +kernel

def row2014 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(332357/625000), (6327421/5000000), (15993571/10000000)⟩],
    .empty⟩

theorem checked2014 : row2014.check Seed.band04.val.rho (Seed.band04.val.signs[15]'(by decide +kernel)) 12 := by decide +kernel

def row2015 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(329037/625000), (6224563/5000000), (15789733/10000000)⟩],
    .empty⟩

theorem checked2015 : row2015.check Seed.band04.val.rho (Seed.band04.val.signs[15]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed143 : SignedCertificate Seed.band04.val.rho
    (Seed.band04.val.signs[15]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row2002, checked2002⟩
  | ⟨1, _⟩ => ⟨row2003, checked2003⟩
  | ⟨2, _⟩ => ⟨row2004, checked2004⟩
  | ⟨3, _⟩ => ⟨row2005, checked2005⟩
  | ⟨4, _⟩ => ⟨row2006, checked2006⟩
  | ⟨5, _⟩ => ⟨row2007, checked2007⟩
  | ⟨6, _⟩ => ⟨row2008, checked2008⟩
  | ⟨7, _⟩ => ⟨row2009, checked2009⟩
  | ⟨8, _⟩ => ⟨row2010, checked2010⟩
  | ⟨9, _⟩ => ⟨row2011, checked2011⟩
  | ⟨10, _⟩ => ⟨row2012, checked2012⟩
  | ⟨11, _⟩ => ⟨row2013, checked2013⟩
  | ⟨12, _⟩ => ⟨row2014, checked2014⟩
  | ⟨13, _⟩ => ⟨row2015, checked2015⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step15.Projection
