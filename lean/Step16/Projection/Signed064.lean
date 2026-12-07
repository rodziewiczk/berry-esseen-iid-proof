module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row896 : ProjectionRecord :=
  ⟨.defect,
    [⟨(277977/312500), (1396453/1000000), (6378961/2500000)⟩],
    .empty⟩

theorem checked896 : row896.check Seed.band02.val.rho (Seed.band02.val.signs[0]'(by decide +kernel)) 0 := by decide +kernel

def row897 : ProjectionRecord :=
  ⟨.defect,
    [⟨(444657/500000), (3488523/2500000), (1019431/400000)⟩],
    .empty⟩

theorem checked897 : row897.check Seed.band02.val.rho (Seed.band02.val.signs[0]'(by decide +kernel)) 1 := by decide +kernel

def row898 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8890817/10000000), (13943201/10000000), (25455251/10000000)⟩],
    .empty⟩

theorem checked898 : row898.check Seed.band02.val.rho (Seed.band02.val.signs[0]'(by decide +kernel)) 2 := by decide +kernel

def row899 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2216687/2500000), (13908113/10000000), (25403413/10000000)⟩],
    .empty⟩

theorem checked899 : row899.check Seed.band02.val.rho (Seed.band02.val.signs[0]'(by decide +kernel)) 3 := by decide +kernel

def row900 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8864027/10000000), (3474089/2500000), (25372003/10000000)⟩],
    .empty⟩

theorem checked900 : row900.check Seed.band02.val.rho (Seed.band02.val.signs[0]'(by decide +kernel)) 4 := by decide +kernel

def row901 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8861107/10000000), (1732409/1250000), (1583759/625000)⟩],
    .empty⟩

theorem checked901 : row901.check Seed.band02.val.rho (Seed.band02.val.signs[0]'(by decide +kernel)) 5 := by decide +kernel

def row902 : ProjectionRecord :=
  ⟨.defect,
    [⟨(885799/1000000), (13812481/10000000), (79087/31250)⟩],
    .empty⟩

theorem checked902 : row902.check Seed.band02.val.rho (Seed.band02.val.signs[0]'(by decide +kernel)) 6 := by decide +kernel

def row903 : ProjectionRecord :=
  ⟨.defect,
    [⟨(354187/400000), (13765727/10000000), (12637547/5000000)⟩],
    .empty⟩

theorem checked903 : row903.check Seed.band02.val.rho (Seed.band02.val.signs[0]'(by decide +kernel)) 7 := by decide +kernel

def row904 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8851163/10000000), (1371901/1000000), (6310477/2500000)⟩],
    .empty⟩

theorem checked904 : row904.check Seed.band02.val.rho (Seed.band02.val.signs[0]'(by decide +kernel)) 8 := by decide +kernel

def row905 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1103581/1250000), (3418083/2500000), (12577609/5000000)⟩],
    .empty⟩

theorem checked905 : row905.check Seed.band02.val.rho (Seed.band02.val.signs[0]'(by decide +kernel)) 9 := by decide +kernel

def row906 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4401531/5000000), (6812847/5000000), (3132487/1250000)⟩],
    .empty⟩

theorem checked906 : row906.check Seed.band02.val.rho (Seed.band02.val.signs[0]'(by decide +kernel)) 10 := by decide +kernel

def row907 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8755953/10000000), (6777833/5000000), (6235863/2500000)⟩],
    .empty⟩

theorem checked907 : row907.check Seed.band02.val.rho (Seed.band02.val.signs[0]'(by decide +kernel)) 11 := by decide +kernel

def row908 : ProjectionRecord :=
  ⟨.defect,
    [⟨(436501/500000), (6754563/5000000), (12423583/5000000)⟩],
    .empty⟩

theorem checked908 : row908.check Seed.band02.val.rho (Seed.band02.val.signs[0]'(by decide +kernel)) 12 := by decide +kernel

def row909 : ProjectionRecord :=
  ⟨.defect,
    [⟨(108799/125000), (3365657/2500000), (4950083/2000000)⟩],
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

end Sharp.Step16.Projection
