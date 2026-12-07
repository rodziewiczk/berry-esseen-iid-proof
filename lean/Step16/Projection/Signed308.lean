module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row4312 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4963909/5000000), (20554533/10000000), (7823377/5000000)⟩],
    .empty⟩

theorem checked4312 : row4312.check Seed.band09.val.rho (Seed.band09.val.signs[20]'(by decide +kernel)) 0 := by decide +kernel

def row4313 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5048481/5000000), (10304737/5000000), (8063703/5000000)⟩],
    .empty⟩

theorem checked4313 : row4313.check Seed.band09.val.rho (Seed.band09.val.signs[20]'(by decide +kernel)) 1 := by decide +kernel

def row4314 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10089489/10000000), (10135383/5000000), (8291617/5000000)⟩],
    .empty⟩

theorem checked4314 : row4314.check Seed.band09.val.rho (Seed.band09.val.signs[20]'(by decide +kernel)) 2 := by decide +kernel

def row4315 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10149347/10000000), (10107403/5000000), (3448937/2000000)⟩],
    .empty⟩

theorem checked4315 : row4315.check Seed.band09.val.rho (Seed.band09.val.signs[20]'(by decide +kernel)) 3 := by decide +kernel

def row4316 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2032293/2000000), (20117729/10000000), (223221/125000)⟩],
    .empty⟩

theorem checked4316 : row4316.check Seed.band09.val.rho (Seed.band09.val.signs[20]'(by decide +kernel)) 4 := by decide +kernel

def row4317 : ProjectionRecord :=
  ⟨.defect,
    [⟨(203987/200000), (20021529/10000000), (9233479/5000000)⟩,
     ⟨(6621531/10000000), (5854253/5000000), (11638373/10000000)⟩],
    .empty⟩

theorem checked4317 : row4317.check Seed.band09.val.rho (Seed.band09.val.signs[20]'(by decide +kernel)) 5 := by decide +kernel

def row4318 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10188093/10000000), (9936319/5000000), (19013929/10000000)⟩,
     ⟨(52931/78125), (11479199/10000000), (3026349/2500000)⟩],
    .empty⟩

theorem checked4318 : row4318.check Seed.band09.val.rho (Seed.band09.val.signs[20]'(by decide +kernel)) 6 := by decide +kernel

def row4319 : ProjectionRecord :=
  ⟨.defect,
    [⟨(635617/625000), (9850599/5000000), (9763799/5000000)⟩,
     ⟨(1396267/2000000), (702493/625000), (313493/250000)⟩],
    .empty⟩

theorem checked4319 : row4319.check Seed.band09.val.rho (Seed.band09.val.signs[20]'(by decide +kernel)) 7 := by decide +kernel

def row4320 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1284237/1250000), (19502537/10000000), (2500119/1250000)⟩,
     ⟨(892609/1250000), (1102097/1000000), (12823463/10000000)⟩],
    .empty⟩

theorem checked4320 : row4320.check Seed.band09.val.rho (Seed.band09.val.signs[20]'(by decide +kernel)) 8 := by decide +kernel

def row4321 : ProjectionRecord :=
  ⟨.defect,
    [⟨(262779/250000), (2410363/1250000), (5109531/2500000)⟩,
     ⟨(7317901/10000000), (1081257/1000000), (2627503/2000000)⟩],
    .empty⟩

theorem checked4321 : row4321.check Seed.band09.val.rho (Seed.band09.val.signs[20]'(by decide +kernel)) 9 := by decide +kernel

def row4322 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5365551/5000000), (19037237/10000000), (20832213/10000000)⟩,
     ⟨(7413161/10000000), (5296751/5000000), (13235023/10000000)⟩,
     ⟨(3535219/5000000), (2011423/2000000), (6072569/5000000)⟩],
    .empty⟩

theorem checked4322 : row4322.check Seed.band09.val.rho (Seed.band09.val.signs[20]'(by decide +kernel)) 10 := by decide +kernel

def row4323 : ProjectionRecord :=
  ⟨.live,
    [⟨(10935817/10000000), (4692321/2500000), (132407/62500)⟩,
     ⟨(7465673/10000000), (5182921/5000000), (1322579/1000000)⟩,
     ⟨(7074987/10000000), (1961361/2000000), (6005419/5000000)⟩,
     ⟨(3520843/5000000), (9745221/10000000), (11893597/10000000)⟩,
     ⟨(703891/1000000), (9739793/10000000), (11883569/10000000)⟩,
     ⟨(7038679/10000000), (1947867/2000000), (1188273/1000000)⟩,
     ⟨(351933/500000), (9739297/10000000), (594133/500000)⟩,
     ⟨(3519329/5000000), (4869647/5000000), (5941327/5000000)⟩],
    .live ⟨⟨(1136770618411417019/2679318325898437500), (1542547707487020481/3462605292031250000)⟩, ⟨(68590549143/79487580224), (22160673869/19871895056)⟩, ⟨(3519329/5000000), (4869647/5000000), (5941327/5000000)⟩⟩⟩

theorem checked4323 : row4323.check Seed.band09.val.rho (Seed.band09.val.signs[20]'(by decide +kernel)) 11 := by decide +kernel

def row4324 : ProjectionRecord :=
  ⟨.live,
    [⟨(346469/312500), (4613359/2500000), (5367789/2500000)⟩,
     ⟨(3718539/5000000), (10126243/10000000), (13015943/10000000)⟩,
     ⟨(7058829/10000000), (4770449/5000000), (1181823/1000000)⟩,
     ⟨(1756319/2500000), (4741079/5000000), (11700107/10000000)⟩,
     ⟨(3511187/5000000), (473841/500000), (1461207/1250000)⟩,
     ⟨(7022123/10000000), (4738177/5000000), (11688749/10000000)⟩,
     ⟨(3511051/5000000), (4738157/5000000), (11688671/10000000)⟩,
     ⟨(70221/100000), (947631/1000000), (1461083/1250000)⟩],
    .live ⟨⟨(1111298618723917019/2653846326210937500), (1542547707487020481/3437040299531250000)⟩, ⟨(67938465951/79487580224), (21997057917/19871895056)⟩, ⟨(70221/100000), (947631/1000000), (1461083/1250000)⟩⟩⟩

theorem checked4324 : row4324.check Seed.band09.val.rho (Seed.band09.val.signs[20]'(by decide +kernel)) 12 := by decide +kernel

def row4325 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(11213387/10000000), (905839/500000), (10850957/5000000)⟩,
     ⟨(1818479/2500000), (2464259/2500000), (1563931/1250000)⟩],
    .empty⟩

theorem checked4325 : row4325.check Seed.band09.val.rho (Seed.band09.val.signs[20]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed308 : SignedCertificate Seed.band09.val.rho
    (Seed.band09.val.signs[20]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row4312, checked4312⟩
  | ⟨1, _⟩ => ⟨row4313, checked4313⟩
  | ⟨2, _⟩ => ⟨row4314, checked4314⟩
  | ⟨3, _⟩ => ⟨row4315, checked4315⟩
  | ⟨4, _⟩ => ⟨row4316, checked4316⟩
  | ⟨5, _⟩ => ⟨row4317, checked4317⟩
  | ⟨6, _⟩ => ⟨row4318, checked4318⟩
  | ⟨7, _⟩ => ⟨row4319, checked4319⟩
  | ⟨8, _⟩ => ⟨row4320, checked4320⟩
  | ⟨9, _⟩ => ⟨row4321, checked4321⟩
  | ⟨10, _⟩ => ⟨row4322, checked4322⟩
  | ⟨11, _⟩ => ⟨row4323, checked4323⟩
  | ⟨12, _⟩ => ⟨row4324, checked4324⟩
  | ⟨13, _⟩ => ⟨row4325, checked4325⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step16.Projection
