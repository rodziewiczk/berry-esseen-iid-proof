module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2002 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4214651/10000000), (15448881/10000000), (7126871/5000000)⟩],
    .empty⟩

theorem checked2002 : row2002.check Seed.band04.val.rho (Seed.band04.val.signs[15]'(by decide +kernel)) 0 := by decide +kernel

def row2003 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4229569/10000000), (15450629/10000000), (14410893/10000000)⟩],
    .empty⟩

theorem checked2003 : row2003.check Seed.band04.val.rho (Seed.band04.val.signs[15]'(by decide +kernel)) 1 := by decide +kernel

def row2004 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4157113/10000000), (3022381/2000000), (581903/400000)⟩],
    .empty⟩

theorem checked2004 : row2004.check Seed.band04.val.rho (Seed.band04.val.signs[15]'(by decide +kernel)) 2 := by decide +kernel

def row2005 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4105273/10000000), (14798257/10000000), (14691763/10000000)⟩],
    .empty⟩

theorem checked2005 : row2005.check Seed.band04.val.rho (Seed.band04.val.signs[15]'(by decide +kernel)) 3 := by decide +kernel

def row2006 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1025867/2500000), (7227271/5000000), (14787611/10000000)⟩],
    .empty⟩

theorem checked2006 : row2006.check Seed.band04.val.rho (Seed.band04.val.signs[15]'(by decide +kernel)) 4 := by decide +kernel

def row2007 : ProjectionRecord :=
  ⟨.defect,
    [⟨(258357/625000), (564349/400000), (14863531/10000000)⟩],
    .empty⟩

theorem checked2007 : row2007.check Seed.band04.val.rho (Seed.band04.val.signs[15]'(by decide +kernel)) 5 := by decide +kernel

def row2008 : ProjectionRecord :=
  ⟨.defect,
    [⟨(207983/500000), (13761099/10000000), (14919801/10000000)⟩],
    .empty⟩

theorem checked2008 : row2008.check Seed.band04.val.rho (Seed.band04.val.signs[15]'(by decide +kernel)) 6 := by decide +kernel

def row2009 : ProjectionRecord :=
  ⟨.defect,
    [⟨(167241/400000), (536581/400000), (7478387/5000000)⟩],
    .empty⟩

theorem checked2009 : row2009.check Seed.band04.val.rho (Seed.band04.val.signs[15]'(by decide +kernel)) 7 := by decide +kernel

def row2010 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2117203/5000000), (3286819/2500000), (15055821/10000000)⟩],
    .empty⟩

theorem checked2010 : row2010.check Seed.band04.val.rho (Seed.band04.val.signs[15]'(by decide +kernel)) 8 := by decide +kernel

def row2011 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2151787/5000000), (12968049/10000000), (3813837/2500000)⟩],
    .empty⟩

theorem checked2011 : row2011.check Seed.band04.val.rho (Seed.band04.val.signs[15]'(by decide +kernel)) 9 := by decide +kernel

def row2012 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2184163/5000000), (12780479/10000000), (15436833/10000000)⟩],
    .empty⟩

theorem checked2012 : row2012.check Seed.band04.val.rho (Seed.band04.val.signs[15]'(by decide +kernel)) 10 := by decide +kernel

def row2013 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4406759/10000000), (251127/200000), (3114839/2000000)⟩],
    .empty⟩

theorem checked2013 : row2013.check Seed.band04.val.rho (Seed.band04.val.signs[15]'(by decide +kernel)) 11 := by decide +kernel

def row2014 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4461859/10000000), (12360467/10000000), (3143843/2000000)⟩],
    .empty⟩

theorem checked2014 : row2014.check Seed.band04.val.rho (Seed.band04.val.signs[15]'(by decide +kernel)) 12 := by decide +kernel

def row2015 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(4414997/10000000), (12158449/10000000), (1939233/1250000)⟩],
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

end Sharp.Seventeen.Projection
