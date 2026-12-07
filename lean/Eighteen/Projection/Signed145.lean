module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2030 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4269681/10000000), (16001079/10000000), (1632749/1250000)⟩],
    .empty⟩

theorem checked2030 : row2030.check Seed.band04.val.rho (Seed.band04.val.signs[17]'(by decide +kernel)) 0 := by decide +kernel

def row2031 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4277307/10000000), (3973079/2500000), (1328253/1000000)⟩],
    .empty⟩

theorem checked2031 : row2031.check Seed.band04.val.rho (Seed.band04.val.signs[17]'(by decide +kernel)) 1 := by decide +kernel

def row2032 : ProjectionRecord :=
  ⟨.defect,
    [⟨(32886/78125), (311481/200000), (2688439/2000000)⟩],
    .empty⟩

theorem checked2032 : row2032.check Seed.band04.val.rho (Seed.band04.val.signs[17]'(by decide +kernel)) 2 := by decide +kernel

def row2033 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6499/15625), (763853/500000), (2721853/2000000)⟩],
    .empty⟩

theorem checked2033 : row2033.check Seed.band04.val.rho (Seed.band04.val.signs[17]'(by decide +kernel)) 3 := by decide +kernel

def row2034 : ProjectionRecord :=
  ⟨.defect,
    [⟨(408947/1000000), (14954169/10000000), (6865647/5000000)⟩],
    .empty⟩

theorem checked2034 : row2034.check Seed.band04.val.rho (Seed.band04.val.signs[17]'(by decide +kernel)) 4 := by decide +kernel

def row2035 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4050193/10000000), (2939701/2000000), (13897929/10000000)⟩],
    .empty⟩

theorem checked2035 : row2035.check Seed.band04.val.rho (Seed.band04.val.signs[17]'(by decide +kernel)) 5 := by decide +kernel

def row2036 : ProjectionRecord :=
  ⟨.defect,
    [⟨(253007/625000), (3644947/2500000), (7095481/5000000)⟩],
    .empty⟩

theorem checked2036 : row2036.check Seed.band04.val.rho (Seed.band04.val.signs[17]'(by decide +kernel)) 6 := by decide +kernel

def row2037 : ProjectionRecord :=
  ⟨.defect,
    [⟨(160989/400000), (2885247/2000000), (14442137/10000000)⟩],
    .empty⟩

theorem checked2037 : row2037.check Seed.band04.val.rho (Seed.band04.val.signs[17]'(by decide +kernel)) 7 := by decide +kernel

def row2038 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1022221/2500000), (222861/156250), (14676693/10000000)⟩],
    .empty⟩

theorem checked2038 : row2038.check Seed.band04.val.rho (Seed.band04.val.signs[17]'(by decide +kernel)) 8 := by decide +kernel

def row2039 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2077831/5000000), (1409067/1000000), (232723/156250)⟩],
    .empty⟩

theorem checked2039 : row2039.check Seed.band04.val.rho (Seed.band04.val.signs[17]'(by decide +kernel)) 9 := by decide +kernel

def row2040 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4218913/10000000), (1390923/1000000), (7547281/5000000)⟩],
    .empty⟩

theorem checked2040 : row2040.check Seed.band04.val.rho (Seed.band04.val.signs[17]'(by decide +kernel)) 10 := by decide +kernel

def row2041 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4278323/10000000), (13719101/10000000), (7638649/5000000)⟩,
     ⟨(104709/400000), (6999023/10000000), (1056407/1250000)⟩],
    .empty⟩

theorem checked2041 : row2041.check Seed.band04.val.rho (Seed.band04.val.signs[17]'(by decide +kernel)) 11 := by decide +kernel

def row2042 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(4333609/10000000), (676031/500000), (3860563/2500000)⟩],
    .empty⟩

theorem checked2042 : row2042.check Seed.band04.val.rho (Seed.band04.val.signs[17]'(by decide +kernel)) 12 := by decide +kernel

def row2043 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(4354593/10000000), (13314147/10000000), (15476471/10000000)⟩],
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

end Sharp.Eighteen.Projection
