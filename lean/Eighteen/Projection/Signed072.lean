module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1008 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4919777/10000000), (1808073/1250000), (18331333/10000000)⟩],
    .empty⟩

theorem checked1008 : row1008.check Seed.band02.val.rho (Seed.band02.val.signs[8]'(by decide +kernel)) 0 := by decide +kernel

def row1009 : ProjectionRecord :=
  ⟨.defect,
    [⟨(197301/400000), (7171487/5000000), (3667357/2000000)⟩],
    .empty⟩

theorem checked1009 : row1009.check Seed.band02.val.rho (Seed.band02.val.signs[8]'(by decide +kernel)) 1 := by decide +kernel

def row1010 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4926147/10000000), (882591/625000), (9156353/5000000)⟩],
    .empty⟩

theorem checked1010 : row1010.check Seed.band02.val.rho (Seed.band02.val.signs[8]'(by decide +kernel)) 2 := by decide +kernel

def row1011 : ProjectionRecord :=
  ⟨.defect,
    [⟨(987123/2000000), (13925149/10000000), (9152409/5000000)⟩],
    .empty⟩

theorem checked1011 : row1011.check Seed.band02.val.rho (Seed.band02.val.signs[8]'(by decide +kernel)) 3 := by decide +kernel

def row1012 : ProjectionRecord :=
  ⟨.defect,
    [⟨(988679/2000000), (13728919/10000000), (4572587/2500000)⟩],
    .empty⟩

theorem checked1012 : row1012.check Seed.band02.val.rho (Seed.band02.val.signs[8]'(by decide +kernel)) 4 := by decide +kernel

def row1013 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4949463/10000000), (676641/500000), (4567349/2500000)⟩],
    .empty⟩

theorem checked1013 : row1013.check Seed.band02.val.rho (Seed.band02.val.signs[8]'(by decide +kernel)) 5 := by decide +kernel

def row1014 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4953797/10000000), (1667113/1250000), (18242063/10000000)⟩],
    .empty⟩

theorem checked1014 : row1014.check Seed.band02.val.rho (Seed.band02.val.signs[8]'(by decide +kernel)) 6 := by decide +kernel

def row1015 : ProjectionRecord :=
  ⟨.defect,
    [⟨(493241/1000000), (6553307/5000000), (18177871/10000000)⟩],
    .empty⟩

theorem checked1015 : row1015.check Seed.band02.val.rho (Seed.band02.val.signs[8]'(by decide +kernel)) 7 := by decide +kernel

def row1016 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1233307/2500000), (12911219/10000000), (4534547/2500000)⟩],
    .empty⟩

theorem checked1016 : row1016.check Seed.band02.val.rho (Seed.band02.val.signs[8]'(by decide +kernel)) 8 := by decide +kernel

def row1017 : ProjectionRecord :=
  ⟨.defect,
    [⟨(493227/1000000), (2544181/2000000), (9046211/5000000)⟩],
    .empty⟩

theorem checked1017 : row1017.check Seed.band02.val.rho (Seed.band02.val.signs[8]'(by decide +kernel)) 9 := by decide +kernel

def row1018 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2456173/5000000), (12510579/10000000), (18018923/10000000)⟩],
    .empty⟩

theorem checked1018 : row1018.check Seed.band02.val.rho (Seed.band02.val.signs[8]'(by decide +kernel)) 10 := by decide +kernel

def row1019 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2453911/5000000), (6162201/5000000), (17961361/10000000)⟩],
    .empty⟩

theorem checked1019 : row1019.check Seed.band02.val.rho (Seed.band02.val.signs[8]'(by decide +kernel)) 11 := by decide +kernel

def row1020 : ProjectionRecord :=
  ⟨.defect,
    [⟨(980303/2000000), (12138593/10000000), (17898019/10000000)⟩],
    .empty⟩

theorem checked1020 : row1020.check Seed.band02.val.rho (Seed.band02.val.signs[8]'(by decide +kernel)) 12 := by decide +kernel

def row1021 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4828103/10000000), (476863/400000), (2205129/1250000)⟩],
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

end Sharp.Eighteen.Projection
