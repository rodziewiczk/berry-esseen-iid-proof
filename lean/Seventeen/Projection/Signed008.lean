module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row112 : ProjectionRecord :=
  ⟨.defect,
    [⟨(194169/625000), (2467369/2000000), (13310657/10000000)⟩],
    .empty⟩

theorem checked112 : row112.check Seed.band00.val.rho (Seed.band00.val.signs[8]'(by decide +kernel)) 0 := by decide +kernel

def row113 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3109279/10000000), (61631/50000), (13322327/10000000)⟩],
    .empty⟩

theorem checked113 : row113.check Seed.band00.val.rho (Seed.band00.val.signs[8]'(by decide +kernel)) 1 := by decide +kernel

def row114 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1555847/5000000), (6128233/5000000), (3333239/2500000)⟩],
    .empty⟩

theorem checked114 : row114.check Seed.band00.val.rho (Seed.band00.val.signs[8]'(by decide +kernel)) 2 := by decide +kernel

def row115 : ProjectionRecord :=
  ⟨.defect,
    [⟨(622789/2000000), (12177323/10000000), (13342547/10000000)⟩],
    .empty⟩

theorem checked115 : row115.check Seed.band00.val.rho (Seed.band00.val.signs[8]'(by decide +kernel)) 3 := by decide +kernel

def row116 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3116029/10000000), (6049091/5000000), (6675551/5000000)⟩],
    .empty⟩

theorem checked116 : row116.check Seed.band00.val.rho (Seed.band00.val.signs[8]'(by decide +kernel)) 4 := by decide +kernel

def row117 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3117943/10000000), (12019047/10000000), (106869/80000)⟩],
    .empty⟩

theorem checked117 : row117.check Seed.band00.val.rho (Seed.band00.val.signs[8]'(by decide +kernel)) 5 := by decide +kernel

def row118 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3101971/10000000), (2382091/2000000), (13336903/10000000)⟩],
    .empty⟩

theorem checked118 : row118.check Seed.band00.val.rho (Seed.band00.val.signs[8]'(by decide +kernel)) 6 := by decide +kernel

def row119 : ProjectionRecord :=
  ⟨.defect,
    [⟨(193971/625000), (5915657/5000000), (6671209/5000000)⟩,
     ⟨(1100619/5000000), (3343079/5000000), (4039241/5000000)⟩],
    .empty⟩

theorem checked119 : row119.check Seed.band00.val.rho (Seed.band00.val.signs[8]'(by decide +kernel)) 7 := by decide +kernel

def row120 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1552461/5000000), (1175219/1000000), (1334691/1000000)⟩,
     ⟨(1100531/5000000), (830147/1250000), (8093789/10000000)⟩],
    .empty⟩

theorem checked120 : row120.check Seed.band00.val.rho (Seed.band00.val.signs[8]'(by decide +kernel)) 8 := by decide +kernel

def row121 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3106127/10000000), (11673087/10000000), (13350383/10000000)⟩,
     ⟨(274791/1250000), (131923/200000), (2022589/2500000)⟩],
    .empty⟩

theorem checked121 : row121.check Seed.band00.val.rho (Seed.band00.val.signs[8]'(by decide +kernel)) 9 := by decide +kernel

def row122 : ProjectionRecord :=
  ⟨.defect,
    [⟨(776787/2500000), (11594009/10000000), (13352841/10000000)⟩,
     ⟨(439103/2000000), (1310217/2000000), (2021607/2500000)⟩],
    .empty⟩

theorem checked122 : row122.check Seed.band00.val.rho (Seed.band00.val.signs[8]'(by decide +kernel)) 10 := by decide +kernel

def row123 : ProjectionRecord :=
  ⟨.defect,
    [⟨(194249/625000), (11514961/10000000), (13354287/10000000)⟩,
     ⟨(2192621/10000000), (1301197/2000000), (4041001/5000000)⟩],
    .empty⟩

theorem checked123 : row123.check Seed.band00.val.rho (Seed.band00.val.signs[8]'(by decide +kernel)) 11 := by decide +kernel

def row124 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3106771/10000000), (2287189/2000000), (6672487/5000000)⟩,
     ⟨(437757/2000000), (3230309/5000000), (1008883/1250000)⟩],
    .empty⟩

theorem checked124 : row124.check Seed.band00.val.rho (Seed.band00.val.signs[8]'(by decide +kernel)) 12 := by decide +kernel

def row125 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3093183/10000000), (11356967/10000000), (13270763/10000000)⟩,
     ⟨(1089517/5000000), (400849/625000), (8019007/10000000)⟩],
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

end Sharp.Seventeen.Projection
