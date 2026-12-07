module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row14 : ProjectionRecord :=
  ⟨.defect,
    [⟨(513383/1000000), (6303593/5000000), (17035279/10000000)⟩,
     ⟨(476091/1250000), (7840131/10000000), (10438371/10000000)⟩],
    .empty⟩

theorem checked14 : row14.check Seed.band00.val.rho (Seed.band00.val.signs[1]'(by decide +kernel)) 0 := by decide +kernel

def row15 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1026943/2000000), (12601093/10000000), (17032839/10000000)⟩,
     ⟨(953689/2500000), (1568233/2000000), (2617093/2500000)⟩],
    .empty⟩

theorem checked15 : row15.check Seed.band00.val.rho (Seed.band00.val.signs[1]'(by decide +kernel)) 1 := by decide +kernel

def row16 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1027109/2000000), (6297401/5000000), (17030193/10000000)⟩,
     ⟨(763261/2000000), (3920103/5000000), (10480391/10000000)⟩],
    .empty⟩

theorem checked16 : row16.check Seed.band00.val.rho (Seed.band00.val.signs[1]'(by decide +kernel)) 2 := by decide +kernel

def row17 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5136323/10000000), (12588317/10000000), (851367/500000)⟩,
     ⟨(9543/25000), (3919563/5000000), (10488731/10000000)⟩],
    .empty⟩

theorem checked17 : row17.check Seed.band00.val.rho (Seed.band00.val.signs[1]'(by decide +kernel)) 3 := by decide +kernel

def row18 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2568523/5000000), (12581639/10000000), (17024281/10000000)⟩,
     ⟨(477261/1250000), (3918963/5000000), (524849/500000)⟩],
    .empty⟩

theorem checked18 : row18.check Seed.band00.val.rho (Seed.band00.val.signs[1]'(by decide +kernel)) 4 := by decide +kernel

def row19 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1027543/2000000), (502829/400000), (8510509/5000000)⟩,
     ⟨(238677/625000), (3917127/5000000), (5252489/5000000)⟩],
    .empty⟩

theorem checked19 : row19.check Seed.band00.val.rho (Seed.band00.val.signs[1]'(by decide +kernel)) 5 := by decide +kernel

def row20 : ProjectionRecord :=
  ⟨.defect,
    [⟨(513833/1000000), (12536069/10000000), (17017549/10000000)⟩,
     ⟨(3819471/10000000), (488597/625000), (10512771/10000000)⟩],
    .empty⟩

theorem checked20 : row20.check Seed.band00.val.rho (Seed.band00.val.signs[1]'(by decide +kernel)) 6 := by decide +kernel

def row21 : ProjectionRecord :=
  ⟨.defect,
    [⟨(638797/1250000), (3115873/2500000), (1697953/1000000)⟩,
     ⟨(3818327/10000000), (7797169/10000000), (5256531/5000000)⟩],
    .empty⟩

theorem checked21 : row21.check Seed.band00.val.rho (Seed.band00.val.signs[1]'(by decide +kernel)) 7 := by decide +kernel

def row22 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5110779/10000000), (6214439/5000000), (16975273/10000000)⟩,
     ⟨(954723/2500000), (121569/156250), (2104079/2000000)⟩],
    .empty⟩

theorem checked22 : row22.check Seed.band00.val.rho (Seed.band00.val.signs[1]'(by decide +kernel)) 8 := by decide +kernel

def row23 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1020467/2000000), (2478857/2000000), (3387269/2000000)⟩,
     ⟨(1907537/5000000), (1552493/2000000), (10504237/10000000)⟩],
    .empty⟩

theorem checked23 : row23.check Seed.band00.val.rho (Seed.band00.val.signs[1]'(by decide +kernel)) 9 := by decide +kernel

def row24 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1273459/2500000), (12359713/10000000), (8448603/5000000)⟩,
     ⟨(952337/2500000), (483979/625000), (1310109/1250000)⟩],
    .empty⟩

theorem checked24 : row24.check Seed.band00.val.rho (Seed.band00.val.signs[1]'(by decide +kernel)) 10 := by decide +kernel

def row25 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2542641/5000000), (12325161/10000000), (16857859/10000000)⟩,
     ⟨(3801527/10000000), (1931053/2500000), (653031/625000)⟩],
    .empty⟩

theorem checked25 : row25.check Seed.band00.val.rho (Seed.band00.val.signs[1]'(by decide +kernel)) 11 := by decide +kernel

def row26 : ProjectionRecord :=
  ⟨.defect,
    [⟨(203067/400000), (1536329/1250000), (8409153/5000000)⟩,
     ⟨(75863/200000), (3852387/5000000), (10412911/10000000)⟩],
    .empty⟩

theorem checked26 : row26.check Seed.band00.val.rho (Seed.band00.val.signs[1]'(by decide +kernel)) 12 := by decide +kernel

def row27 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1013603/2000000), (3064031/2500000), (16778551/10000000)⟩,
     ⟨(3784797/10000000), (7685351/10000000), (2594313/2500000)⟩],
    .empty⟩

theorem checked27 : row27.check Seed.band00.val.rho (Seed.band00.val.signs[1]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed001 : SignedCertificate Seed.band00.val.rho
    (Seed.band00.val.signs[1]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row14, checked14⟩
  | ⟨1, _⟩ => ⟨row15, checked15⟩
  | ⟨2, _⟩ => ⟨row16, checked16⟩
  | ⟨3, _⟩ => ⟨row17, checked17⟩
  | ⟨4, _⟩ => ⟨row18, checked18⟩
  | ⟨5, _⟩ => ⟨row19, checked19⟩
  | ⟨6, _⟩ => ⟨row20, checked20⟩
  | ⟨7, _⟩ => ⟨row21, checked21⟩
  | ⟨8, _⟩ => ⟨row22, checked22⟩
  | ⟨9, _⟩ => ⟨row23, checked23⟩
  | ⟨10, _⟩ => ⟨row24, checked24⟩
  | ⟨11, _⟩ => ⟨row25, checked25⟩
  | ⟨12, _⟩ => ⟨row26, checked26⟩
  | ⟨13, _⟩ => ⟨row27, checked27⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step15.Projection
