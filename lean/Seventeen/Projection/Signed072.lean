module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1008 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5283261/10000000), (45507/31250), (9210961/5000000)⟩],
    .empty⟩

theorem checked1008 : row1008.check Seed.band02.val.rho (Seed.band02.val.signs[8]'(by decide +kernel)) 0 := by decide +kernel

def row1009 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5296781/10000000), (3610093/2500000), (18426869/10000000)⟩],
    .empty⟩

theorem checked1009 : row1009.check Seed.band02.val.rho (Seed.band02.val.signs[8]'(by decide +kernel)) 1 := by decide +kernel

def row1010 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5288899/10000000), (1777171/1250000), (3680211/2000000)⟩],
    .empty⟩

theorem checked1010 : row1010.check Seed.band02.val.rho (Seed.band02.val.signs[8]'(by decide +kernel)) 2 := by decide +kernel

def row1011 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5298941/10000000), (2804183/2000000), (9196349/5000000)⟩],
    .empty⟩

theorem checked1011 : row1011.check Seed.band02.val.rho (Seed.band02.val.signs[8]'(by decide +kernel)) 3 := by decide +kernel

def row1012 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2653597/5000000), (13824537/10000000), (9188887/5000000)⟩],
    .empty⟩

theorem checked1012 : row1012.check Seed.band02.val.rho (Seed.band02.val.signs[8]'(by decide +kernel)) 4 := by decide +kernel

def row1013 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5313631/10000000), (13628287/10000000), (9178191/5000000)⟩],
    .empty⟩

theorem checked1013 : row1013.check Seed.band02.val.rho (Seed.band02.val.signs[8]'(by decide +kernel)) 5 := by decide +kernel

def row1014 : ProjectionRecord :=
  ⟨.defect,
    [⟨(531823/1000000), (6716109/5000000), (18328623/10000000)⟩],
    .empty⟩

theorem checked1014 : row1014.check Seed.band02.val.rho (Seed.band02.val.signs[8]'(by decide +kernel)) 6 := by decide +kernel

def row1015 : ProjectionRecord :=
  ⟨.defect,
    [⟨(264689/500000), (13199609/10000000), (9131027/5000000)⟩],
    .empty⟩

theorem checked1015 : row1015.check Seed.band02.val.rho (Seed.band02.val.signs[8]'(by decide +kernel)) 7 := by decide +kernel

def row1016 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5294649/10000000), (1625507/1250000), (9110991/5000000)⟩],
    .empty⟩

theorem checked1016 : row1016.check Seed.band02.val.rho (Seed.band02.val.signs[8]'(by decide +kernel)) 8 := by decide +kernel

def row1017 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1058727/2000000), (2561929/2000000), (18175839/10000000)⟩],
    .empty⟩

theorem checked1017 : row1017.check Seed.band02.val.rho (Seed.band02.val.signs[8]'(by decide +kernel)) 9 := by decide +kernel

def row1018 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2635707/5000000), (6298941/5000000), (18100789/10000000)⟩],
    .empty⟩

theorem checked1018 : row1018.check Seed.band02.val.rho (Seed.band02.val.signs[8]'(by decide +kernel)) 10 := by decide +kernel

def row1019 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5266617/10000000), (3102883/2500000), (18042881/10000000)⟩],
    .empty⟩

theorem checked1019 : row1019.check Seed.band02.val.rho (Seed.band02.val.signs[8]'(by decide +kernel)) 11 := by decide +kernel

def row1020 : ProjectionRecord :=
  ⟨.defect,
    [⟨(657491/1250000), (2445109/2000000), (8989603/5000000)⟩],
    .empty⟩

theorem checked1020 : row1020.check Seed.band02.val.rho (Seed.band02.val.signs[8]'(by decide +kernel)) 12 := by decide +kernel

def row1021 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1295083/2500000), (6003149/5000000), (17720309/10000000)⟩],
    .empty⟩

theorem checked1021 : row1021.check Seed.band02.val.rho (Seed.band02.val.signs[8]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed072 : SignedCertificate Seed.band02.val.rho
    (Seed.band02.val.signs[8]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row1008, checked1008⟩
  | ⟨1, _⟩ => ⟨row1009, checked1009⟩
  | ⟨2, _⟩ => ⟨row1010, checked1010⟩
  | ⟨3, _⟩ => ⟨row1011, checked1011⟩
  | ⟨4, _⟩ => ⟨row1012, checked1012⟩
  | ⟨5, _⟩ => ⟨row1013, checked1013⟩
  | ⟨6, _⟩ => ⟨row1014, checked1014⟩
  | ⟨7, _⟩ => ⟨row1015, checked1015⟩
  | ⟨8, _⟩ => ⟨row1016, checked1016⟩
  | ⟨9, _⟩ => ⟨row1017, checked1017⟩
  | ⟨10, _⟩ => ⟨row1018, checked1018⟩
  | ⟨11, _⟩ => ⟨row1019, checked1019⟩
  | ⟨12, _⟩ => ⟨row1020, checked1020⟩
  | ⟨13, _⟩ => ⟨row1021, checked1021⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Seventeen.Projection
