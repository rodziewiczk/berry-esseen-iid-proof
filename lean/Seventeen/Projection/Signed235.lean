module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row3290 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4399943/5000000), (18914563/10000000), (23489423/10000000)⟩],
    .empty⟩

theorem checked3290 : row3290.check Seed.band07.val.rho (Seed.band07.val.signs[11]'(by decide +kernel)) 0 := by decide +kernel

def row3291 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8891783/10000000), (18493809/10000000), (11762969/5000000)⟩],
    .empty⟩

theorem checked3291 : row3291.check Seed.band07.val.rho (Seed.band07.val.signs[11]'(by decide +kernel)) 1 := by decide +kernel

def row3292 : ProjectionRecord :=
  ⟨.defect,
    [⟨(17881/20000), (17987801/10000000), (23496741/10000000)⟩],
    .empty⟩

theorem checked3292 : row3292.check Seed.band07.val.rho (Seed.band07.val.signs[11]'(by decide +kernel)) 2 := by decide +kernel

def row3293 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4500881/5000000), (1094167/625000), (11726641/5000000)⟩],
    .empty⟩

theorem checked3293 : row3293.check Seed.band07.val.rho (Seed.band07.val.signs[11]'(by decide +kernel)) 3 := by decide +kernel

def row3294 : ProjectionRecord :=
  ⟨.defect,
    [⟨(361877/400000), (4255797/2500000), (23372119/10000000)⟩],
    .empty⟩

theorem checked3294 : row3294.check Seed.band07.val.rho (Seed.band07.val.signs[11]'(by decide +kernel)) 4 := by decide +kernel

def row3295 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9047741/10000000), (257977/156250), (23231151/10000000)⟩],
    .empty⟩

theorem checked3295 : row3295.check Seed.band07.val.rho (Seed.band07.val.signs[11]'(by decide +kernel)) 5 := by decide +kernel

def row3296 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9059961/10000000), (16024447/10000000), (11539821/5000000)⟩],
    .empty⟩

theorem checked3296 : row3296.check Seed.band07.val.rho (Seed.band07.val.signs[11]'(by decide +kernel)) 6 := by decide +kernel

def row3297 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9026219/10000000), (775457/500000), (22870611/10000000)⟩],
    .empty⟩

theorem checked3297 : row3297.check Seed.band07.val.rho (Seed.band07.val.signs[11]'(by decide +kernel)) 7 := by decide +kernel

def row3298 : ProjectionRecord :=
  ⟨.defect,
    [⟨(224449/250000), (14997699/10000000), (11316023/5000000)⟩],
    .empty⟩

theorem checked3298 : row3298.check Seed.band07.val.rho (Seed.band07.val.signs[11]'(by decide +kernel)) 8 := by decide +kernel

def row3299 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1782441/2000000), (2900551/2000000), (2795333/1250000)⟩],
    .empty⟩

theorem checked3299 : row3299.check Seed.band07.val.rho (Seed.band07.val.signs[11]'(by decide +kernel)) 9 := by decide +kernel

def row3300 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8832351/10000000), (14010621/10000000), (22066359/10000000)⟩],
    .empty⟩

theorem checked3300 : row3300.check Seed.band07.val.rho (Seed.band07.val.signs[11]'(by decide +kernel)) 10 := by decide +kernel

def row3301 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8737319/10000000), (13520529/10000000), (2717899/1250000)⟩],
    .empty⟩

theorem checked3301 : row3301.check Seed.band07.val.rho (Seed.band07.val.signs[11]'(by decide +kernel)) 11 := by decide +kernel

def row3302 : ProjectionRecord :=
  ⟨.defect,
    [⟨(537501/625000), (3252741/2500000), (2671479/1250000)⟩],
    .empty⟩

theorem checked3302 : row3302.check Seed.band07.val.rho (Seed.band07.val.signs[11]'(by decide +kernel)) 12 := by decide +kernel

def row3303 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8396317/10000000), (12629191/10000000), (10411391/5000000)⟩],
    .empty⟩

theorem checked3303 : row3303.check Seed.band07.val.rho (Seed.band07.val.signs[11]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed235 : SignedCertificate Seed.band07.val.rho
    (Seed.band07.val.signs[11]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row3290, checked3290⟩
  | ⟨1, _⟩ => ⟨row3291, checked3291⟩
  | ⟨2, _⟩ => ⟨row3292, checked3292⟩
  | ⟨3, _⟩ => ⟨row3293, checked3293⟩
  | ⟨4, _⟩ => ⟨row3294, checked3294⟩
  | ⟨5, _⟩ => ⟨row3295, checked3295⟩
  | ⟨6, _⟩ => ⟨row3296, checked3296⟩
  | ⟨7, _⟩ => ⟨row3297, checked3297⟩
  | ⟨8, _⟩ => ⟨row3298, checked3298⟩
  | ⟨9, _⟩ => ⟨row3299, checked3299⟩
  | ⟨10, _⟩ => ⟨row3300, checked3300⟩
  | ⟨11, _⟩ => ⟨row3301, checked3301⟩
  | ⟨12, _⟩ => ⟨row3302, checked3302⟩
  | ⟨13, _⟩ => ⟨row3303, checked3303⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Seventeen.Projection
