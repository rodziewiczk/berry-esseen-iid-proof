module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row896 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8281269/10000000), (13869281/10000000), (1017133/400000)⟩],
    .empty⟩

theorem checked896 : row896.check Seed.band02.val.rho (Seed.band02.val.signs[0]'(by decide +kernel)) 0 := by decide +kernel

def row897 : ProjectionRecord :=
  ⟨.defect,
    [⟨(33117/40000), (6929469/5000000), (507967/200000)⟩],
    .empty⟩

theorem checked897 : row897.check Seed.band02.val.rho (Seed.band02.val.signs[0]'(by decide +kernel)) 1 := by decide +kernel

def row898 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2069261/2500000), (13848143/10000000), (25367919/10000000)⟩],
    .empty⟩

theorem checked898 : row898.check Seed.band02.val.rho (Seed.band02.val.signs[0]'(by decide +kernel)) 2 := by decide +kernel

def row899 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8255687/10000000), (13814547/10000000), (25317429/10000000)⟩],
    .empty⟩

theorem checked899 : row899.check Seed.band02.val.rho (Seed.band02.val.signs[0]'(by decide +kernel)) 3 := by decide +kernel

def row900 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8253107/10000000), (2760577/2000000), (6321527/2500000)⟩],
    .empty⟩

theorem checked900 : row900.check Seed.band02.val.rho (Seed.band02.val.signs[0]'(by decide +kernel)) 4 := by decide +kernel

def row901 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8250341/10000000), (2753181/2000000), (25254339/10000000)⟩],
    .empty⟩

theorem checked901 : row901.check Seed.band02.val.rho (Seed.band02.val.signs[0]'(by decide +kernel)) 5 := by decide +kernel

def row902 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8247389/10000000), (6859611/5000000), (25222123/10000000)⟩],
    .empty⟩

theorem checked902 : row902.check Seed.band02.val.rho (Seed.band02.val.signs[0]'(by decide +kernel)) 6 := by decide +kernel

def row903 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2061063/2500000), (106817/78125), (3148683/1250000)⟩],
    .empty⟩

theorem checked903 : row903.check Seed.band02.val.rho (Seed.band02.val.signs[0]'(by decide +kernel)) 7 := by decide +kernel

def row904 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8240929/10000000), (13625969/10000000), (5031273/2000000)⟩],
    .empty⟩

theorem checked904 : row904.check Seed.band02.val.rho (Seed.band02.val.signs[0]'(by decide +kernel)) 8 := by decide +kernel

def row905 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1027469/1250000), (67897/50000), (25069681/10000000)⟩],
    .empty⟩

theorem checked905 : row905.check Seed.band02.val.rho (Seed.band02.val.signs[0]'(by decide +kernel)) 9 := by decide +kernel

def row906 : ProjectionRecord :=
  ⟨.defect,
    [⟨(819569/1000000), (13532871/10000000), (1560897/625000)⟩],
    .empty⟩

theorem checked906 : row906.check Seed.band02.val.rho (Seed.band02.val.signs[0]'(by decide +kernel)) 10 := by decide +kernel

def row907 : ProjectionRecord :=
  ⟨.defect,
    [⟨(254771/312500), (13464331/10000000), (12429571/5000000)⟩],
    .empty⟩

theorem checked907 : row907.check Seed.band02.val.rho (Seed.band02.val.signs[0]'(by decide +kernel)) 11 := by decide +kernel

def row908 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1625657/2000000), (13417901/10000000), (24762849/10000000)⟩],
    .empty⟩

theorem checked908 : row908.check Seed.band02.val.rho (Seed.band02.val.signs[0]'(by decide +kernel)) 12 := by decide +kernel

def row909 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4051871/5000000), (1671439/1250000), (24666089/10000000)⟩],
    .empty⟩

theorem checked909 : row909.check Seed.band02.val.rho (Seed.band02.val.signs[0]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed064 : SignedCertificate Seed.band02.val.rho
    (Seed.band02.val.signs[0]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row896, checked896⟩
  | ⟨1, _⟩ => ⟨row897, checked897⟩
  | ⟨2, _⟩ => ⟨row898, checked898⟩
  | ⟨3, _⟩ => ⟨row899, checked899⟩
  | ⟨4, _⟩ => ⟨row900, checked900⟩
  | ⟨5, _⟩ => ⟨row901, checked901⟩
  | ⟨6, _⟩ => ⟨row902, checked902⟩
  | ⟨7, _⟩ => ⟨row903, checked903⟩
  | ⟨8, _⟩ => ⟨row904, checked904⟩
  | ⟨9, _⟩ => ⟨row905, checked905⟩
  | ⟨10, _⟩ => ⟨row906, checked906⟩
  | ⟨11, _⟩ => ⟨row907, checked907⟩
  | ⟨12, _⟩ => ⟨row908, checked908⟩
  | ⟨13, _⟩ => ⟨row909, checked909⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Seventeen.Projection
