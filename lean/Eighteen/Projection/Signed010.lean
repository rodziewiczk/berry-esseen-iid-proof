module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row140 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1278113/5000000), (3037291/2500000), (12203371/10000000)⟩],
    .empty⟩

theorem checked140 : row140.check Seed.band00.val.rho (Seed.band00.val.signs[10]'(by decide +kernel)) 0 := by decide +kernel

def row141 : ProjectionRecord :=
  ⟨.defect,
    [⟨(31987/125000), (6067589/5000000), (12221653/10000000)⟩],
    .empty⟩

theorem checked141 : row141.check Seed.band00.val.rho (Seed.band00.val.signs[10]'(by decide +kernel)) 1 := by decide +kernel

def row142 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2561547/10000000), (1506127/1250000), (3059683/2500000)⟩],
    .empty⟩

theorem checked142 : row142.check Seed.band00.val.rho (Seed.band00.val.signs[10]'(by decide +kernel)) 2 := by decide +kernel

def row143 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2563983/10000000), (5981403/5000000), (1225461/1000000)⟩],
    .empty⟩

theorem checked143 : row143.check Seed.band00.val.rho (Seed.band00.val.signs[10]'(by decide +kernel)) 3 := by decide +kernel

def row144 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2566263/10000000), (2375311/2000000), (12269289/10000000)⟩],
    .empty⟩

theorem checked144 : row144.check Seed.band00.val.rho (Seed.band00.val.signs[10]'(by decide +kernel)) 4 := by decide +kernel

def row145 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2568383/10000000), (5895133/5000000), (3070693/2500000)⟩],
    .empty⟩

theorem checked145 : row145.check Seed.band00.val.rho (Seed.band00.val.signs[10]'(by decide +kernel)) 5 := by decide +kernel

def row146 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2570339/10000000), (5851973/5000000), (6147531/5000000)⟩],
    .empty⟩

theorem checked146 : row146.check Seed.band00.val.rho (Seed.band00.val.signs[10]'(by decide +kernel)) 6 := by decide +kernel

def row147 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2572127/10000000), (11617599/10000000), (6153081/5000000)⟩],
    .empty⟩

theorem checked147 : row147.check Seed.band00.val.rho (Seed.band00.val.signs[10]'(by decide +kernel)) 7 := by decide +kernel

def row148 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2573743/10000000), (1153123/1000000), (6158037/5000000)⟩],
    .empty⟩

theorem checked148 : row148.check Seed.band00.val.rho (Seed.band00.val.signs[10]'(by decide +kernel)) 8 := by decide +kernel

def row149 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1279709/5000000), (11415909/10000000), (12296717/10000000)⟩,
     ⟨(443077/2500000), (3107879/5000000), (1845971/2500000)⟩],
    .empty⟩

theorem checked149 : row149.check Seed.band00.val.rho (Seed.band00.val.signs[10]'(by decide +kernel)) 9 := by decide +kernel

def row150 : ProjectionRecord :=
  ⟨.defect,
    [⟨(64017/250000), (11329471/10000000), (12304313/10000000)⟩,
     ⟨(442361/2500000), (192707/312500), (7381367/10000000)⟩],
    .empty⟩

theorem checked150 : row150.check Seed.band00.val.rho (Seed.band00.val.signs[10]'(by decide +kernel)) 10 := by decide +kernel

def row151 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2561759/10000000), (11243027/10000000), (12310731/10000000)⟩,
     ⟨(1766503/10000000), (3058721/5000000), (7378291/10000000)⟩],
    .empty⟩

theorem checked151 : row151.check Seed.band00.val.rho (Seed.band00.val.signs[10]'(by decide +kernel)) 11 := by decide +kernel

def row152 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2562653/10000000), (1394573/1250000), (6157987/5000000)⟩,
     ⟨(440871/2500000), (6068219/10000000), (3687327/5000000)⟩],
    .empty⟩

theorem checked152 : row152.check Seed.band00.val.rho (Seed.band00.val.signs[10]'(by decide +kernel)) 12 := by decide +kernel

def row153 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2551/10000), (5535073/5000000), (1530883/1250000)⟩,
     ⟨(1754873/10000000), (752183/1250000), (7326089/10000000)⟩],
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

end Sharp.Eighteen.Projection
