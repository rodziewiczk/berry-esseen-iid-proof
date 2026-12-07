module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row3248 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6555337/5000000), (242103/125000), (2838473/1000000)⟩],
    .empty⟩

theorem checked3248 : row3248.check Seed.band07.val.rho (Seed.band07.val.signs[8]'(by decide +kernel)) 0 := by decide +kernel

def row3249 : ProjectionRecord :=
  ⟨.defect,
    [⟨(13128579/10000000), (18911941/10000000), (7055653/2500000)⟩],
    .empty⟩

theorem checked3249 : row3249.check Seed.band07.val.rho (Seed.band07.val.signs[8]'(by decide +kernel)) 1 := by decide +kernel

def row3250 : ProjectionRecord :=
  ⟨.defect,
    [⟨(13132683/10000000), (2305199/1250000), (28033357/10000000)⟩],
    .empty⟩

theorem checked3250 : row3250.check Seed.band07.val.rho (Seed.band07.val.signs[8]'(by decide +kernel)) 2 := by decide +kernel

def row3251 : ProjectionRecord :=
  ⟨.defect,
    [⟨(13156099/10000000), (18000949/10000000), (13920643/5000000)⟩],
    .empty⟩

theorem checked3251 : row3251.check Seed.band07.val.rho (Seed.band07.val.signs[8]'(by decide +kernel)) 3 := by decide +kernel

def row3252 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6562663/5000000), (8764741/5000000), (27596323/10000000)⟩],
    .empty⟩

theorem checked3252 : row3252.check Seed.band07.val.rho (Seed.band07.val.signs[8]'(by decide +kernel)) 4 := by decide +kernel

def row3253 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2614857/2000000), (8527869/5000000), (13661713/5000000)⟩],
    .empty⟩

theorem checked3253 : row3253.check Seed.band07.val.rho (Seed.band07.val.signs[8]'(by decide +kernel)) 5 := by decide +kernel

def row3254 : ProjectionRecord :=
  ⟨.defect,
    [⟨(13009499/10000000), (829269/500000), (13514053/5000000)⟩],
    .empty⟩

theorem checked3254 : row3254.check Seed.band07.val.rho (Seed.band07.val.signs[8]'(by decide +kernel)) 6 := by decide +kernel

def row3255 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12925251/10000000), (16113911/10000000), (26707373/10000000)⟩],
    .empty⟩

theorem checked3255 : row3255.check Seed.band07.val.rho (Seed.band07.val.signs[8]'(by decide +kernel)) 7 := by decide +kernel

def row3256 : ProjectionRecord :=
  ⟨.defect,
    [⟨(128277/100000), (15649477/10000000), (26366253/10000000)⟩],
    .empty⟩

theorem checked3256 : row3256.check Seed.band07.val.rho (Seed.band07.val.signs[8]'(by decide +kernel)) 8 := by decide +kernel

def row3257 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12714427/10000000), (3800147/2500000), (26003849/10000000)⟩,
     ⟨(8318353/10000000), (9977903/10000000), (15778129/10000000)⟩],
    .empty⟩

theorem checked3257 : row3257.check Seed.band07.val.rho (Seed.band07.val.signs[8]'(by decide +kernel)) 9 := by decide +kernel

def row3258 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12543431/10000000), (14720191/10000000), (5118507/2000000)⟩,
     ⟨(4118021/5000000), (4837449/5000000), (3875589/2500000)⟩],
    .empty⟩

theorem checked3258 : row3258.check Seed.band07.val.rho (Seed.band07.val.signs[8]'(by decide +kernel)) 10 := by decide +kernel

def row3259 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6190301/5000000), (14260329/10000000), (503547/200000)⟩,
     ⟨(2036463/2500000), (9374137/10000000), (1521457/1000000)⟩],
    .empty⟩

theorem checked3259 : row3259.check Seed.band07.val.rho (Seed.band07.val.signs[8]'(by decide +kernel)) 11 := by decide +kernel

def row3260 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12195077/10000000), (689829/500000), (1546123/625000)⟩,
     ⟨(8047777/10000000), (9079267/10000000), (2982459/2000000)⟩],
    .empty⟩

theorem checked3260 : row3260.check Seed.band07.val.rho (Seed.band07.val.signs[8]'(by decide +kernel)) 12 := by decide +kernel

def row3261 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(2930219/2500000), (6660173/5000000), (2378147/1000000)⟩],
    .empty⟩

theorem checked3261 : row3261.check Seed.band07.val.rho (Seed.band07.val.signs[8]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed232 : SignedCertificate Seed.band07.val.rho
    (Seed.band07.val.signs[8]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row3248, checked3248⟩
  | ⟨1, _⟩ => ⟨row3249, checked3249⟩
  | ⟨2, _⟩ => ⟨row3250, checked3250⟩
  | ⟨3, _⟩ => ⟨row3251, checked3251⟩
  | ⟨4, _⟩ => ⟨row3252, checked3252⟩
  | ⟨5, _⟩ => ⟨row3253, checked3253⟩
  | ⟨6, _⟩ => ⟨row3254, checked3254⟩
  | ⟨7, _⟩ => ⟨row3255, checked3255⟩
  | ⟨8, _⟩ => ⟨row3256, checked3256⟩
  | ⟨9, _⟩ => ⟨row3257, checked3257⟩
  | ⟨10, _⟩ => ⟨row3258, checked3258⟩
  | ⟨11, _⟩ => ⟨row3259, checked3259⟩
  | ⟨12, _⟩ => ⟨row3260, checked3260⟩
  | ⟨13, _⟩ => ⟨row3261, checked3261⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step15.Projection
