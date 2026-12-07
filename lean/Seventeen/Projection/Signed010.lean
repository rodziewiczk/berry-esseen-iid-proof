module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row140 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2759171/10000000), (12240779/10000000), (12294853/10000000)⟩],
    .empty⟩

theorem checked140 : row140.check Seed.band00.val.rho (Seed.band00.val.signs[10]'(by decide +kernel)) 0 := by decide +kernel

def row141 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2762061/10000000), (12226653/10000000), (3078229/2500000)⟩],
    .empty⟩

theorem checked141 : row141.check Seed.band00.val.rho (Seed.band00.val.signs[10]'(by decide +kernel)) 1 := by decide +kernel

def row142 : ProjectionRecord :=
  ⟨.defect,
    [⟨(691199/2500000), (12140529/10000000), (6164889/5000000)⟩],
    .empty⟩

theorem checked142 : row142.check Seed.band00.val.rho (Seed.band00.val.signs[10]'(by decide +kernel)) 2 := by decide +kernel

def row143 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2767369/10000000), (6027179/5000000), (12345443/10000000)⟩],
    .empty⟩

theorem checked143 : row143.check Seed.band00.val.rho (Seed.band00.val.signs[10]'(by decide +kernel)) 3 := by decide +kernel

def row144 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1384889/5000000), (2393629/2000000), (12359911/10000000)⟩],
    .empty⟩

theorem checked144 : row144.check Seed.band00.val.rho (Seed.band00.val.signs[10]'(by decide +kernel)) 4 := by decide +kernel

def row145 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2772017/10000000), (2376379/2000000), (6186593/5000000)⟩,
     ⟨(238647/1250000), (6466529/10000000), (296151/400000)⟩],
    .empty⟩

theorem checked145 : row145.check Seed.band00.val.rho (Seed.band00.val.signs[10]'(by decide +kernel)) 5 := by decide +kernel

def row146 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2774081/10000000), (5897807/5000000), (1238527/1000000)⟩,
     ⟨(381781/2000000), (6424121/10000000), (7423687/10000000)⟩],
    .empty⟩

theorem checked146 : row146.check Seed.band00.val.rho (Seed.band00.val.signs[10]'(by decide +kernel)) 6 := by decide +kernel

def row147 : ProjectionRecord :=
  ⟨.defect,
    [⟨(86749/312500), (11709307/10000000), (12396167/10000000)⟩,
     ⟨(954319/5000000), (99609/156250), (7443211/10000000)⟩],
    .empty⟩

theorem checked147 : row147.check Seed.band00.val.rho (Seed.band00.val.signs[10]'(by decide +kernel)) 7 := by decide +kernel

def row148 : ProjectionRecord :=
  ⟨.defect,
    [⟨(347209/1250000), (11622979/10000000), (12405879/10000000)⟩,
     ⟨(1908373/10000000), (1581441/2500000), (7462341/10000000)⟩],
    .empty⟩

theorem checked148 : row148.check Seed.band00.val.rho (Seed.band00.val.signs[10]'(by decide +kernel)) 8 := by decide +kernel

def row149 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1380739/5000000), (2301249/2000000), (12384899/10000000)⟩,
     ⟨(1905133/10000000), (313741/500000), (3728817/5000000)⟩],
    .empty⟩

theorem checked149 : row149.check Seed.band00.val.rho (Seed.band00.val.signs[10]'(by decide +kernel)) 9 := by decide +kernel

def row150 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1381403/5000000), (11419847/10000000), (12392303/10000000)⟩,
     ⟨(951071/5000000), (3112751/5000000), (7455291/10000000)⟩],
    .empty⟩

theorem checked150 : row150.check Seed.band00.val.rho (Seed.band00.val.signs[10]'(by decide +kernel)) 10 := by decide +kernel

def row151 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2763941/10000000), (11333443/10000000), (3099633/2500000)⟩,
     ⟨(474767/2500000), (6176133/10000000), (3726193/5000000)⟩],
    .empty⟩

theorem checked151 : row151.check Seed.band00.val.rho (Seed.band00.val.signs[10]'(by decide +kernel)) 11 := by decide +kernel

def row152 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2764879/10000000), (35147/31250), (12403589/10000000)⟩,
     ⟨(1895909/10000000), (3063359/5000000), (1862229/2500000)⟩],
    .empty⟩

theorem checked152 : row152.check Seed.band00.val.rho (Seed.band00.val.signs[10]'(by decide +kernel)) 12 := by decide +kernel

def row153 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1376251/5000000), (5580321/5000000), (12334683/10000000)⟩,
     ⟨(942967/5000000), (6075581/10000000), (924317/1250000)⟩],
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

end Sharp.Seventeen.Projection
