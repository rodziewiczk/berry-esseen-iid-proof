module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2030 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5001417/10000000), (16227439/10000000), (13306481/10000000)⟩],
    .empty⟩

theorem checked2030 : row2030.check Seed.band04.val.rho (Seed.band04.val.signs[17]'(by decide +kernel)) 0 := by decide +kernel

def row2031 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5014451/10000000), (8060959/5000000), (6764333/5000000)⟩],
    .empty⟩

theorem checked2031 : row2031.check Seed.band04.val.rho (Seed.band04.val.signs[17]'(by decide +kernel)) 1 := by decide +kernel

def row2032 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4937769/10000000), (3160747/2000000), (13685517/10000000)⟩],
    .empty⟩

theorem checked2032 : row2032.check Seed.band04.val.rho (Seed.band04.val.signs[17]'(by decide +kernel)) 2 := by decide +kernel

def row2033 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2442081/5000000), (7754873/5000000), (13852813/10000000)⟩],
    .empty⟩

theorem checked2033 : row2033.check Seed.band04.val.rho (Seed.band04.val.signs[17]'(by decide +kernel)) 3 := by decide +kernel

def row2034 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4805179/10000000), (3796757/2500000), (698609/500000)⟩],
    .empty⟩

theorem checked2034 : row2034.check Seed.band04.val.rho (Seed.band04.val.signs[17]'(by decide +kernel)) 4 := by decide +kernel

def row2035 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4761009/10000000), (1866429/1250000), (14136107/10000000)⟩],
    .empty⟩

theorem checked2035 : row2035.check Seed.band04.val.rho (Seed.band04.val.signs[17]'(by decide +kernel)) 5 := by decide +kernel

def row2036 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4761869/10000000), (14816499/10000000), (3607559/2500000)⟩],
    .empty⟩

theorem checked2036 : row2036.check Seed.band04.val.rho (Seed.band04.val.signs[17]'(by decide +kernel)) 6 := by decide +kernel

def row2037 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4735671/10000000), (14663879/10000000), (3669919/2500000)⟩],
    .empty⟩

theorem checked2037 : row2037.check Seed.band04.val.rho (Seed.band04.val.signs[17]'(by decide +kernel)) 7 := by decide +kernel

def row2038 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4806853/10000000), (2900341/2000000), (2982519/2000000)⟩],
    .empty⟩

theorem checked2038 : row2038.check Seed.band04.val.rho (Seed.band04.val.signs[17]'(by decide +kernel)) 8 := by decide +kernel

def row2039 : ProjectionRecord :=
  ⟨.defect,
    [⟨(488241/1000000), (1791281/1250000), (7564319/5000000)⟩,
     ⟨(374169/1250000), (3716923/5000000), (1728479/2000000)⟩],
    .empty⟩

theorem checked2039 : row2039.check Seed.band04.val.rho (Seed.band04.val.signs[17]'(by decide +kernel)) 9 := by decide +kernel

def row2040 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4953981/10000000), (14149801/10000000), (7663747/5000000)⟩,
     ⟨(1511163/5000000), (364889/500000), (4334377/5000000)⟩],
    .empty⟩

theorem checked2040 : row2040.check Seed.band04.val.rho (Seed.band04.val.signs[17]'(by decide +kernel)) 10 := by decide +kernel

def row2041 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5021211/10000000), (13960671/10000000), (15508899/10000000)⟩,
     ⟨(1524427/5000000), (3579709/5000000), (1736921/2000000)⟩],
    .empty⟩

theorem checked2041 : row2041.check Seed.band04.val.rho (Seed.band04.val.signs[17]'(by decide +kernel)) 11 := by decide +kernel

def row2042 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5083781/10000000), (1720399/1250000), (125381/80000)⟩,
     ⟨(1536423/5000000), (3509517/5000000), (8689763/10000000)⟩],
    .empty⟩

theorem checked2042 : row2042.check Seed.band04.val.rho (Seed.band04.val.signs[17]'(by decide +kernel)) 12 := by decide +kernel

def row2043 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(638453/1250000), (6778857/5000000), (3926613/2500000)⟩],
    .empty⟩

theorem checked2043 : row2043.check Seed.band04.val.rho (Seed.band04.val.signs[17]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed145 : SignedCertificate Seed.band04.val.rho
    (Seed.band04.val.signs[17]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row2030, checked2030⟩
  | ⟨1, _⟩ => ⟨row2031, checked2031⟩
  | ⟨2, _⟩ => ⟨row2032, checked2032⟩
  | ⟨3, _⟩ => ⟨row2033, checked2033⟩
  | ⟨4, _⟩ => ⟨row2034, checked2034⟩
  | ⟨5, _⟩ => ⟨row2035, checked2035⟩
  | ⟨6, _⟩ => ⟨row2036, checked2036⟩
  | ⟨7, _⟩ => ⟨row2037, checked2037⟩
  | ⟨8, _⟩ => ⟨row2038, checked2038⟩
  | ⟨9, _⟩ => ⟨row2039, checked2039⟩
  | ⟨10, _⟩ => ⟨row2040, checked2040⟩
  | ⟨11, _⟩ => ⟨row2041, checked2041⟩
  | ⟨12, _⟩ => ⟨row2042, checked2042⟩
  | ⟨13, _⟩ => ⟨row2043, checked2043⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step16.Projection
