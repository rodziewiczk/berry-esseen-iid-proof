module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1008 : ProjectionRecord :=
  ⟨.defect,
    [⟨(310787/500000), (926521/625000), (18665179/10000000)⟩],
    .empty⟩

theorem checked1008 : row1008.check Seed.band02.val.rho (Seed.band02.val.signs[8]'(by decide +kernel)) 0 := by decide +kernel

def row1009 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6231123/10000000), (3675449/2500000), (3733759/2000000)⟩],
    .empty⟩

theorem checked1009 : row1009.check Seed.band02.val.rho (Seed.band02.val.signs[8]'(by decide +kernel)) 1 := by decide +kernel

def row1010 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3109407/5000000), (14475003/10000000), (9319249/5000000)⟩],
    .empty⟩

theorem checked1010 : row1010.check Seed.band02.val.rho (Seed.band02.val.signs[8]'(by decide +kernel)) 2 := by decide +kernel

def row1011 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1557561/2500000), (14278179/10000000), (2328613/1250000)⟩],
    .empty⟩

theorem checked1011 : row1011.check Seed.band02.val.rho (Seed.band02.val.signs[8]'(by decide +kernel)) 3 := by decide +kernel

def row1012 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6239641/10000000), (7040713/5000000), (1163299/625000)⟩],
    .empty⟩

theorem checked1012 : row1012.check Seed.band02.val.rho (Seed.band02.val.signs[8]'(by decide +kernel)) 4 := by decide +kernel

def row1013 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1561743/2500000), (13884797/10000000), (18590237/10000000)⟩],
    .empty⟩

theorem checked1013 : row1013.check Seed.band02.val.rho (Seed.band02.val.signs[8]'(by decide +kernel)) 5 := by decide +kernel

def row1014 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1563053/2500000), (13688343/10000000), (9280681/5000000)⟩],
    .empty⟩

theorem checked1014 : row1014.check Seed.band02.val.rho (Seed.band02.val.signs[8]'(by decide +kernel)) 6 := by decide +kernel

def row1015 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1554821/2500000), (13450041/10000000), (18488857/10000000)⟩],
    .empty⟩

theorem checked1015 : row1015.check Seed.band02.val.rho (Seed.band02.val.signs[8]'(by decide +kernel)) 7 := by decide +kernel

def row1016 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6220279/10000000), (13254091/10000000), (9223881/5000000)⟩,
     ⟨(4270163/10000000), (8092237/10000000), (5515513/5000000)⟩],
    .empty⟩

theorem checked1016 : row1016.check Seed.band02.val.rho (Seed.band02.val.signs[8]'(by decide +kernel)) 8 := by decide +kernel

def row1017 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6219131/10000000), (13058471/10000000), (3680127/2000000)⟩,
     ⟨(4259687/10000000), (31901/40000), (5497417/5000000)⟩],
    .empty⟩

theorem checked1017 : row1017.check Seed.band02.val.rho (Seed.band02.val.signs[8]'(by decide +kernel)) 9 := by decide +kernel

def row1018 : ProjectionRecord :=
  ⟨.defect,
    [⟨(309529/500000), (100263/78125), (9160789/5000000)⟩,
     ⟨(2124081/5000000), (981941/1250000), (2190847/2000000)⟩],
    .empty⟩

theorem checked1018 : row1018.check Seed.band02.val.rho (Seed.band02.val.signs[8]'(by decide +kernel)) 10 := by decide +kernel

def row1019 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1546281/2500000), (12646643/10000000), (1141423/625000)⟩,
     ⟨(4236703/10000000), (1547623/2000000), (1091537/1000000)⟩],
    .empty⟩

theorem checked1019 : row1019.check Seed.band02.val.rho (Seed.band02.val.signs[8]'(by decide +kernel)) 11 := by decide +kernel

def row1020 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6177511/10000000), (12460213/10000000), (4549557/2500000)⟩,
     ⟨(4224193/10000000), (1524113/2000000), (2718193/2500000)⟩],
    .empty⟩

theorem checked1020 : row1020.check Seed.band02.val.rho (Seed.band02.val.signs[8]'(by decide +kernel)) 12 := by decide +kernel

def row1021 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6081893/10000000), (1529431/1250000), (89673/50000)⟩,
     ⟨(2091037/5000000), (1498463/2000000), (10705859/10000000)⟩],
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

end Sharp.Step15.Projection
