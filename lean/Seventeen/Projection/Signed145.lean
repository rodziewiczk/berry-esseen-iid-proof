module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2030 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4605011/10000000), (8051941/5000000), (2634619/2000000)⟩],
    .empty⟩

theorem checked2030 : row2030.check Seed.band04.val.rho (Seed.band04.val.signs[17]'(by decide +kernel)) 0 := by decide +kernel

def row2031 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1153757/2500000), (15996659/10000000), (267889/200000)⟩],
    .empty⟩

theorem checked2031 : row2031.check Seed.band04.val.rho (Seed.band04.val.signs[17]'(by decide +kernel)) 1 := by decide +kernel

def row2032 : ProjectionRecord :=
  ⟨.defect,
    [⟨(908601/2000000), (489951/312500), (13552827/10000000)⟩],
    .empty⟩

theorem checked2032 : row2032.check Seed.band04.val.rho (Seed.band04.val.signs[17]'(by decide +kernel)) 2 := by decide +kernel

def row2033 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4491169/10000000), (961427/625000), (6860009/5000000)⟩],
    .empty⟩

theorem checked2033 : row2033.check Seed.band04.val.rho (Seed.band04.val.signs[17]'(by decide +kernel)) 3 := by decide +kernel

def row2034 : ProjectionRecord :=
  ⟨.defect,
    [⟨(441701/1000000), (7530011/5000000), (13840827/10000000)⟩],
    .empty⟩

theorem checked2034 : row2034.check Seed.band04.val.rho (Seed.band04.val.signs[17]'(by decide +kernel)) 4 := by decide +kernel

def row2035 : ProjectionRecord :=
  ⟨.defect,
    [⟨(437543/1000000), (2960879/2000000), (14006227/10000000)⟩],
    .empty⟩

theorem checked2035 : row2035.check Seed.band04.val.rho (Seed.band04.val.signs[17]'(by decide +kernel)) 5 := by decide +kernel

def row2036 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2187303/5000000), (1835929/1250000), (7149891/5000000)⟩],
    .empty⟩

theorem checked2036 : row2036.check Seed.band04.val.rho (Seed.band04.val.signs[17]'(by decide +kernel)) 6 := by decide +kernel

def row2037 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1087473/2500000), (14534311/10000000), (2910033/2000000)⟩],
    .empty⟩

theorem checked2037 : row2037.check Seed.band04.val.rho (Seed.band04.val.signs[17]'(by decide +kernel)) 7 := by decide +kernel

def row2038 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2208693/5000000), (14371623/10000000), (591359/400000)⟩],
    .empty⟩

theorem checked2038 : row2038.check Seed.band04.val.rho (Seed.band04.val.signs[17]'(by decide +kernel)) 8 := by decide +kernel

def row2039 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4488283/10000000), (14199641/10000000), (15000853/10000000)⟩],
    .empty⟩

theorem checked2039 : row2039.check Seed.band04.val.rho (Seed.band04.val.signs[17]'(by decide +kernel)) 9 := by decide +kernel

def row2040 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4555437/10000000), (700933/500000), (15200489/10000000)⟩,
     ⟨(1395649/5000000), (3604719/5000000), (8543593/10000000)⟩],
    .empty⟩

theorem checked2040 : row2040.check Seed.band04.val.rho (Seed.band04.val.signs[17]'(by decide +kernel)) 10 := by decide +kernel

def row2041 : ProjectionRecord :=
  ⟨.defect,
    [⟨(923703/2000000), (13828993/10000000), (15382617/10000000)⟩,
     ⟨(2815223/10000000), (707131/1000000), (8556211/10000000)⟩],
    .empty⟩

theorem checked2041 : row2041.check Seed.band04.val.rho (Seed.band04.val.signs[17]'(by decide +kernel)) 11 := by decide +kernel

def row2042 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2338609/5000000), (545239/400000), (3886753/2500000)⟩,
     ⟨(2836787/10000000), (6931263/10000000), (1711619/2000000)⟩],
    .empty⟩

theorem checked2042 : row2042.check Seed.band04.val.rho (Seed.band04.val.signs[17]'(by decide +kernel)) 12 := by decide +kernel

def row2043 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(4699541/10000000), (13424961/10000000), (15581053/10000000)⟩],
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

end Sharp.Seventeen.Projection
