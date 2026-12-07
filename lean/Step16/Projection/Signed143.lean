module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2002 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1147001/2500000), (15583427/10000000), (7196367/5000000)⟩],
    .empty⟩

theorem checked2002 : row2002.check Seed.band04.val.rho (Seed.band04.val.signs[15]'(by decide +kernel)) 0 := by decide +kernel

def row2003 : ProjectionRecord :=
  ⟨.defect,
    [⟨(115097/250000), (15583981/10000000), (14548157/10000000)⟩],
    .empty⟩

theorem checked2003 : row2003.check Seed.band04.val.rho (Seed.band04.val.signs[15]'(by decide +kernel)) 1 := by decide +kernel

def row2004 : ProjectionRecord :=
  ⟨.defect,
    [⟨(282921/625000), (1524537/1000000), (7341589/5000000)⟩],
    .empty⟩

theorem checked2004 : row2004.check Seed.band04.val.rho (Seed.band04.val.signs[15]'(by decide +kernel)) 2 := by decide +kernel

def row2005 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4473123/10000000), (14933471/10000000), (7413693/5000000)⟩],
    .empty⟩

theorem checked2005 : row2005.check Seed.band04.val.rho (Seed.band04.val.signs[15]'(by decide +kernel)) 3 := by decide +kernel

def row2006 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4470453/10000000), (583597/400000), (7460853/5000000)⟩],
    .empty⟩

theorem checked2006 : row2006.check Seed.band04.val.rho (Seed.band04.val.signs[15]'(by decide +kernel)) 4 := by decide +kernel

def row2007 : ProjectionRecord :=
  ⟨.defect,
    [⟨(225129/500000), (7122153/5000000), (14996177/10000000)⟩],
    .empty⟩

theorem checked2007 : row2007.check Seed.band04.val.rho (Seed.band04.val.signs[15]'(by decide +kernel)) 5 := by decide +kernel

def row2008 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4530137/10000000), (1737113/1250000), (15051077/10000000)⟩],
    .empty⟩

theorem checked2008 : row2008.check Seed.band04.val.rho (Seed.band04.val.signs[15]'(by decide +kernel)) 6 := by decide +kernel

def row2009 : ProjectionRecord :=
  ⟨.defect,
    [⟨(284551/625000), (6775283/5000000), (377169/250000)⟩],
    .empty⟩

theorem checked2009 : row2009.check Seed.band04.val.rho (Seed.band04.val.signs[15]'(by decide +kernel)) 7 := by decide +kernel

def row2010 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2304867/5000000), (2656687/2000000), (7592263/5000000)⟩],
    .empty⟩

theorem checked2010 : row2010.check Seed.band04.val.rho (Seed.band04.val.signs[15]'(by decide +kernel)) 8 := by decide +kernel

def row2011 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4683469/10000000), (13104767/10000000), (15383209/10000000)⟩],
    .empty⟩

theorem checked2011 : row2011.check Seed.band04.val.rho (Seed.band04.val.signs[15]'(by decide +kernel)) 9 := by decide +kernel

def row2012 : ProjectionRecord :=
  ⟨.defect,
    [⟨(594063/1250000), (6458879/5000000), (15563917/10000000)⟩],
    .empty⟩

theorem checked2012 : row2012.check Seed.band04.val.rho (Seed.band04.val.signs[15]'(by decide +kernel)) 10 := by decide +kernel

def row2013 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4791919/10000000), (6346289/5000000), (1962381/1250000)⟩],
    .empty⟩

theorem checked2013 : row2013.check Seed.band04.val.rho (Seed.band04.val.signs[15]'(by decide +kernel)) 11 := by decide +kernel

def row2014 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(2425337/5000000), (2498343/2000000), (15843433/10000000)⟩],
    .empty⟩

theorem checked2014 : row2014.check Seed.band04.val.rho (Seed.band04.val.signs[15]'(by decide +kernel)) 12 := by decide +kernel

def row2015 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(60011/125000), (12290159/10000000), (15638777/10000000)⟩],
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

end Sharp.Step16.Projection
