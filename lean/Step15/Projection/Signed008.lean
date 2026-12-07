module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row112 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3689097/10000000), (12581797/10000000), (13550759/10000000)⟩,
     ⟨(322163/1250000), (7072661/10000000), (4035287/5000000)⟩],
    .empty⟩

theorem checked112 : row112.check Seed.band00.val.rho (Seed.band00.val.signs[8]'(by decide +kernel)) 0 := by decide +kernel

def row113 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3692371/10000000), (12571809/10000000), (13563641/10000000)⟩,
     ⟨(2581417/10000000), (7073819/10000000), (1623689/2000000)⟩],
    .empty⟩

theorem checked113 : row113.check Seed.band00.val.rho (Seed.band00.val.signs[8]'(by decide +kernel)) 1 := by decide +kernel

def row114 : ProjectionRecord :=
  ⟨.defect,
    [⟨(923869/2500000), (6250027/5000000), (13575527/10000000)⟩,
     ⟨(323209/1250000), (3521063/5000000), (4082859/5000000)⟩],
    .empty⟩

theorem checked114 : row114.check Seed.band00.val.rho (Seed.band00.val.signs[8]'(by decide +kernel)) 2 := by decide +kernel

def row115 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3698407/10000000), (6210487/5000000), (679321/500000)⟩,
     ⟨(129503/500000), (7006393/10000000), (2053097/2500000)⟩],
    .empty⟩

theorem checked115 : row115.check Seed.band00.val.rho (Seed.band00.val.signs[8]'(by decide +kernel)) 3 := by decide +kernel

def row116 : ProjectionRecord :=
  ⟨.defect,
    [⟨(92529/250000), (12341897/10000000), (13596323/10000000)⟩,
     ⟨(518481/2000000), (1394101/2000000), (2061081/2500000)⟩],
    .empty⟩

theorem checked116 : row116.check Seed.band00.val.rho (Seed.band00.val.signs[8]'(by decide +kernel)) 4 := by decide +kernel

def row117 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3703733/10000000), (12262827/10000000), (13605239/10000000)⟩,
     ⟨(518579/2000000), (3467233/5000000), (8263557/10000000)⟩],
    .empty⟩

theorem checked117 : row117.check Seed.band00.val.rho (Seed.band00.val.signs[8]'(by decide +kernel)) 5 := by decide +kernel

def row118 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1853061/5000000), (12183767/10000000), (1361317/1000000)⟩,
     ⟨(2593383/10000000), (3449139/5000000), (8282443/10000000)⟩],
    .empty⟩

theorem checked118 : row118.check Seed.band00.val.rho (Seed.band00.val.signs[8]'(by decide +kernel)) 6 := by decide +kernel

def row119 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3685129/10000000), (12071501/10000000), (13588341/10000000)⟩,
     ⟨(2593251/10000000), (6852269/10000000), (207419/250000)⟩],
    .empty⟩

theorem checked119 : row119.check Seed.band00.val.rho (Seed.band00.val.signs[8]'(by decide +kernel)) 7 := by decide +kernel

def row120 : ProjectionRecord :=
  ⟨.defect,
    [⟨(184357/500000), (2398489/2000000), (6797183/5000000)⟩,
     ⟨(1296711/5000000), (1361383/2000000), (2078273/2500000)⟩],
    .empty⟩

theorem checked120 : row120.check Seed.band00.val.rho (Seed.band00.val.signs[8]'(by decide +kernel)) 8 := by decide +kernel

def row121 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3688957/10000000), (11913411/10000000), (2719883/2000000)⟩,
     ⟨(32383/125000), (845189/1250000), (8310951/10000000)⟩],
    .empty⟩

theorem checked121 : row121.check Seed.band00.val.rho (Seed.band00.val.signs[8]'(by decide +kernel)) 9 := by decide +kernel

def row122 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1845289/5000000), (5917201/5000000), (3400873/2500000)⟩,
     ⟨(2587767/10000000), (3358031/5000000), (332333/400000)⟩],
    .empty⟩

theorem checked122 : row122.check Seed.band00.val.rho (Seed.band00.val.signs[8]'(by decide +kernel)) 10 := by decide +kernel

def row123 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3691999/10000000), (11755423/10000000), (68033/50000)⟩,
     ⟨(2584803/10000000), (6670569/10000000), (8305211/10000000)⟩],
    .empty⟩

theorem checked123 : row123.check Seed.band00.val.rho (Seed.band00.val.signs[8]'(by decide +kernel)) 11 := by decide +kernel

def row124 : ProjectionRecord :=
  ⟨.defect,
    [⟨(922773/2500000), (5838239/5000000), (13599049/10000000)⟩,
     ⟨(515597/2000000), (827971/1250000), (8282343/10000000)⟩],
    .empty⟩

theorem checked124 : row124.check Seed.band00.val.rho (Seed.band00.val.signs[8]'(by decide +kernel)) 12 := by decide +kernel

def row125 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3676029/10000000), (11597571/10000000), (13526959/10000000)⟩,
     ⟨(256199/1000000), (6573191/10000000), (8211027/10000000)⟩],
    .empty⟩

theorem checked125 : row125.check Seed.band00.val.rho (Seed.band00.val.signs[8]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed008 : SignedCertificate Seed.band00.val.rho
    (Seed.band00.val.signs[8]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row112, checked112⟩
  | ⟨1, _⟩ => ⟨row113, checked113⟩
  | ⟨2, _⟩ => ⟨row114, checked114⟩
  | ⟨3, _⟩ => ⟨row115, checked115⟩
  | ⟨4, _⟩ => ⟨row116, checked116⟩
  | ⟨5, _⟩ => ⟨row117, checked117⟩
  | ⟨6, _⟩ => ⟨row118, checked118⟩
  | ⟨7, _⟩ => ⟨row119, checked119⟩
  | ⟨8, _⟩ => ⟨row120, checked120⟩
  | ⟨9, _⟩ => ⟨row121, checked121⟩
  | ⟨10, _⟩ => ⟨row122, checked122⟩
  | ⟨11, _⟩ => ⟨row123, checked123⟩
  | ⟨12, _⟩ => ⟨row124, checked124⟩
  | ⟨13, _⟩ => ⟨row125, checked125⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step15.Projection
