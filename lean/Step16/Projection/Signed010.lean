module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row140 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1500291/5000000), (1235249/1000000), (3101601/2500000)⟩],
    .empty⟩

theorem checked140 : row140.check Seed.band00.val.rho (Seed.band00.val.signs[10]'(by decide +kernel)) 0 := by decide +kernel

def row141 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3003647/10000000), (6169099/5000000), (3106051/2500000)⟩,
     ⟨(257329/1250000), (669481/1000000), (3669671/5000000)⟩],
    .empty⟩

theorem checked141 : row141.check Seed.band00.val.rho (Seed.band00.val.signs[10]'(by decide +kernel)) 1 := by decide +kernel

def row142 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1503273/5000000), (12252123/10000000), (1555101/1250000)⟩,
     ⟨(412263/2000000), (3328251/5000000), (7386503/10000000)⟩],
    .empty⟩

theorem checked142 : row142.check Seed.band00.val.rho (Seed.band00.val.signs[10]'(by decide +kernel)) 2 := by decide +kernel

def row143 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1504637/5000000), (12166001/10000000), (1557027/1250000)⟩,
     ⟨(2064143/10000000), (6617993/10000000), (7433037/10000000)⟩],
    .empty⟩

theorem checked143 : row143.check Seed.band00.val.rho (Seed.band00.val.signs[10]'(by decide +kernel)) 3 := by decide +kernel

def row144 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3011827/10000000), (12079839/10000000), (389701/312500)⟩,
     ⟨(1033207/5000000), (6579287/10000000), (7473589/10000000)⟩],
    .empty⟩

theorem checked144 : row144.check Seed.band00.val.rho (Seed.band00.val.signs[10]'(by decide +kernel)) 4 := by decide +kernel

def row145 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1507099/5000000), (11993639/10000000), (12483457/10000000)⟩,
     ⟨(1033103/5000000), (6540389/10000000), (1498799/2000000)⟩],
    .empty⟩

theorem checked145 : row145.check Seed.band00.val.rho (Seed.band00.val.signs[10]'(by decide +kernel)) 5 := by decide +kernel

def row146 : ProjectionRecord :=
  ⟨.defect,
    [⟨(47131/156250), (11907409/10000000), (195239/156250)⟩,
     ⟨(2066027/10000000), (6497761/10000000), (7514183/10000000)⟩],
    .empty⟩

theorem checked146 : row146.check Seed.band00.val.rho (Seed.band00.val.signs[10]'(by decide +kernel)) 6 := by decide +kernel

def row147 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3018381/10000000), (5910577/5000000), (250119/200000)⟩,
     ⟨(1032941/5000000), (6448419/10000000), (7534191/10000000)⟩],
    .empty⟩

theorem checked147 : row147.check Seed.band00.val.rho (Seed.band00.val.signs[10]'(by decide +kernel)) 7 := by decide +kernel

def row148 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3020183/10000000), (11734877/10000000), (12515423/10000000)⟩,
     ⟨(2065737/10000000), (1599751/2500000), (3776901/5000000)⟩],
    .empty⟩

theorem checked148 : row148.check Seed.band00.val.rho (Seed.band00.val.signs[10]'(by decide +kernel)) 8 := by decide +kernel

def row149 : ProjectionRecord :=
  ⟨.defect,
    [⟨(750413/2500000), (11616473/10000000), (12492513/10000000)⟩,
     ⟨(2062171/10000000), (3173803/5000000), (7548013/10000000)⟩],
    .empty⟩

theorem checked149 : row149.check Seed.band00.val.rho (Seed.band00.val.signs[10]'(by decide +kernel)) 9 := by decide +kernel

def row150 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1501527/5000000), (5765063/5000000), (1562461/1250000)⟩,
     ⟨(1029517/5000000), (6298077/10000000), (7545779/10000000)⟩],
    .empty⟩

theorem checked150 : row150.check Seed.band00.val.rho (Seed.band00.val.signs[10]'(by decide +kernel)) 10 := by decide +kernel

def row151 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12017/40000), (457751/400000), (12505691/10000000)⟩,
     ⟨(102791/500000), (1562123/2500000), (188577/250000)⟩],
    .empty⟩

theorem checked151 : row151.check Seed.band00.val.rho (Seed.band00.val.signs[10]'(by decide +kernel)) 11 := by decide +kernel

def row152 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3005237/10000000), (709839/625000), (6255263/5000000)⟩,
     ⟨(1026257/5000000), (774857/1250000), (1884953/2500000)⟩],
    .empty⟩

theorem checked152 : row152.check Seed.band00.val.rho (Seed.band00.val.signs[10]'(by decide +kernel)) 12 := by decide +kernel

def row153 : ProjectionRecord :=
  ⟨.defect,
    [⟨(74801/250000), (5635539/5000000), (12441629/10000000)⟩,
     ⟨(509809/2500000), (1229237/2000000), (1867797/2500000)⟩],
    .empty⟩

theorem checked153 : row153.check Seed.band00.val.rho (Seed.band00.val.signs[10]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed010 : SignedCertificate Seed.band00.val.rho
    (Seed.band00.val.signs[10]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row140, checked140⟩
  | ⟨1, _⟩ => ⟨row141, checked141⟩
  | ⟨2, _⟩ => ⟨row142, checked142⟩
  | ⟨3, _⟩ => ⟨row143, checked143⟩
  | ⟨4, _⟩ => ⟨row144, checked144⟩
  | ⟨5, _⟩ => ⟨row145, checked145⟩
  | ⟨6, _⟩ => ⟨row146, checked146⟩
  | ⟨7, _⟩ => ⟨row147, checked147⟩
  | ⟨8, _⟩ => ⟨row148, checked148⟩
  | ⟨9, _⟩ => ⟨row149, checked149⟩
  | ⟨10, _⟩ => ⟨row150, checked150⟩
  | ⟨11, _⟩ => ⟨row151, checked151⟩
  | ⟨12, _⟩ => ⟨row152, checked152⟩
  | ⟨13, _⟩ => ⟨row153, checked153⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step16.Projection
