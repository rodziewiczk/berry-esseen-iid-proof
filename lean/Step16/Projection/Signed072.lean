module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1008 : ProjectionRecord :=
  ⟨.defect,
    [⟨(713669/1250000), (14680371/10000000), (2316441/1250000)⟩],
    .empty⟩

theorem checked1008 : row1008.check Seed.band02.val.rho (Seed.band02.val.signs[8]'(by decide +kernel)) 0 := by decide +kernel

def row1009 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2861871/5000000), (14558197/10000000), (18535871/10000000)⟩],
    .empty⟩

theorem checked1009 : row1009.check Seed.band02.val.rho (Seed.band02.val.signs[8]'(by decide +kernel)) 1 := by decide +kernel

def row1010 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5713933/10000000), (3583363/2500000), (18508007/10000000)⟩],
    .empty⟩

theorem checked1010 : row1010.check Seed.band02.val.rho (Seed.band02.val.signs[8]'(by decide +kernel)) 2 := by decide +kernel

def row1011 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5724623/10000000), (14136829/10000000), (18499089/10000000)⟩],
    .empty⟩

theorem checked1011 : row1011.check Seed.band02.val.rho (Seed.band02.val.signs[8]'(by decide +kernel)) 3 := by decide +kernel

def row1012 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5733411/10000000), (13940279/10000000), (18483623/10000000)⟩],
    .empty⟩

theorem checked1012 : row1012.check Seed.band02.val.rho (Seed.band02.val.signs[8]'(by decide +kernel)) 4 := by decide +kernel

def row1013 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2870133/5000000), (2748771/2000000), (9230853/5000000)⟩],
    .empty⟩

theorem checked1013 : row1013.check Seed.band02.val.rho (Seed.band02.val.signs[8]'(by decide +kernel)) 5 := by decide +kernel

def row1014 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1436291/2500000), (1354761/1000000), (115209/62500)⟩],
    .empty⟩

theorem checked1014 : row1014.check Seed.band02.val.rho (Seed.band02.val.signs[8]'(by decide +kernel)) 6 := by decide +kernel

def row1015 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5716941/10000000), (266247/200000), (4591031/2500000)⟩],
    .empty⟩

theorem checked1015 : row1015.check Seed.band02.val.rho (Seed.band02.val.signs[8]'(by decide +kernel)) 7 := by decide +kernel

def row1016 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1429467/2500000), (13116613/10000000), (18323587/10000000)⟩],
    .empty⟩

theorem checked1016 : row1016.check Seed.band02.val.rho (Seed.band02.val.signs[8]'(by decide +kernel)) 8 := by decide +kernel

def row1017 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5716791/10000000), (3230303/2500000), (18276997/10000000)⟩],
    .empty⟩

theorem checked1017 : row1017.check Seed.band02.val.rho (Seed.band02.val.signs[8]'(by decide +kernel)) 9 := by decide +kernel

def row1018 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5691751/10000000), (12703847/10000000), (3640023/2000000)⟩],
    .empty⟩

theorem checked1018 : row1018.check Seed.band02.val.rho (Seed.band02.val.signs[8]'(by decide +kernel)) 10 := by decide +kernel

def row1019 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1137329/2000000), (6258649/5000000), (18141797/10000000)⟩],
    .empty⟩

theorem checked1019 : row1019.check Seed.band02.val.rho (Seed.band02.val.signs[8]'(by decide +kernel)) 11 := by decide +kernel

def row1020 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(1419881/2500000), (6165553/5000000), (18077727/10000000)⟩],
    .empty⟩

theorem checked1020 : row1020.check Seed.band02.val.rho (Seed.band02.val.signs[8]'(by decide +kernel)) 12 := by decide +kernel

def row1021 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(1398157/2500000), (756831/625000), (8908317/5000000)⟩],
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

end Sharp.Step16.Projection
