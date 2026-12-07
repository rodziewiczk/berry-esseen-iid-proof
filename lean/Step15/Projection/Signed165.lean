module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2310 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6187481/5000000), (8682401/5000000), (28647829/10000000)⟩],
    .empty⟩

theorem checked2310 : row2310.check Seed.band05.val.rho (Seed.band05.val.signs[5]'(by decide +kernel)) 0 := by decide +kernel

def row2311 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6175923/5000000), (17108043/10000000), (28478997/10000000)⟩],
    .empty⟩

theorem checked2311 : row2311.check Seed.band05.val.rho (Seed.band05.val.signs[5]'(by decide +kernel)) 1 := by decide +kernel

def row2312 : ProjectionRecord :=
  ⟨.defect,
    [⟨(615113/500000), (16783211/10000000), (7070931/2500000)⟩],
    .empty⟩

theorem checked2312 : row2312.check Seed.band05.val.rho (Seed.band05.val.signs[5]'(by decide +kernel)) 2 := by decide +kernel

def row2313 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12295869/10000000), (330093/200000), (28115073/10000000)⟩],
    .empty⟩

theorem checked2313 : row2313.check Seed.band05.val.rho (Seed.band05.val.signs[5]'(by decide +kernel)) 3 := by decide +kernel

def row2314 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6126289/5000000), (16199289/10000000), (27912703/10000000)⟩],
    .empty⟩

theorem checked2314 : row2314.check Seed.band05.val.rho (Seed.band05.val.signs[5]'(by decide +kernel)) 4 := by decide +kernel

def row2315 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12202787/10000000), (15894941/10000000), (13849959/5000000)⟩],
    .empty⟩

theorem checked2315 : row2315.check Seed.band05.val.rho (Seed.band05.val.signs[5]'(by decide +kernel)) 5 := by decide +kernel

def row2316 : ProjectionRecord :=
  ⟨.defect,
    [⟨(761003/625000), (3904601/2500000), (13749517/5000000)⟩],
    .empty⟩

theorem checked2316 : row2316.check Seed.band05.val.rho (Seed.band05.val.signs[5]'(by decide +kernel)) 6 := by decide +kernel

def row2317 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3023703/2500000), (15299473/10000000), (27252401/10000000)⟩],
    .empty⟩

theorem checked2317 : row2317.check Seed.band05.val.rho (Seed.band05.val.signs[5]'(by decide +kernel)) 7 := by decide +kernel

def row2318 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12025817/10000000), (3752041/2500000), (27010071/10000000)⟩],
    .empty⟩

theorem checked2318 : row2318.check Seed.band05.val.rho (Seed.band05.val.signs[5]'(by decide +kernel)) 8 := by decide +kernel

def row2319 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2983419/2500000), (7352523/5000000), (1069837/400000)⟩],
    .empty⟩

theorem checked2319 : row2319.check Seed.band05.val.rho (Seed.band05.val.signs[5]'(by decide +kernel)) 9 := by decide +kernel

def row2320 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11852677/10000000), (2883611/2000000), (1655351/625000)⟩,
     ⟨(2044631/2500000), (9939209/10000000), (323153/200000)⟩],
    .empty⟩

theorem checked2320 : row2320.check Seed.band05.val.rho (Seed.band05.val.signs[5]'(by decide +kernel)) 10 := by decide +kernel

def row2321 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11765893/10000000), (14132473/10000000), (13108373/5000000)⟩,
     ⟨(2035877/2500000), (487619/500000), (16012659/10000000)⟩],
    .empty⟩

theorem checked2321 : row2321.check Seed.band05.val.rho (Seed.band05.val.signs[5]'(by decide +kernel)) 11 := by decide +kernel

def row2322 : ProjectionRecord :=
  ⟨.defect,
    [⟨(727677/625000), (13834839/10000000), (12948487/5000000)⟩,
     ⟨(8093621/10000000), (9561473/10000000), (15828941/10000000)⟩],
    .empty⟩

theorem checked2322 : row2322.check Seed.band05.val.rho (Seed.band05.val.signs[5]'(by decide +kernel)) 12 := by decide +kernel

def row2323 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(2273281/2000000), (211757/156250), (12618501/5000000)⟩],
    .empty⟩

theorem checked2323 : row2323.check Seed.band05.val.rho (Seed.band05.val.signs[5]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed165 : SignedCertificate Seed.band05.val.rho
    (Seed.band05.val.signs[5]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row2310, checked2310⟩
  | ⟨1, _⟩ => ⟨row2311, checked2311⟩
  | ⟨2, _⟩ => ⟨row2312, checked2312⟩
  | ⟨3, _⟩ => ⟨row2313, checked2313⟩
  | ⟨4, _⟩ => ⟨row2314, checked2314⟩
  | ⟨5, _⟩ => ⟨row2315, checked2315⟩
  | ⟨6, _⟩ => ⟨row2316, checked2316⟩
  | ⟨7, _⟩ => ⟨row2317, checked2317⟩
  | ⟨8, _⟩ => ⟨row2318, checked2318⟩
  | ⟨9, _⟩ => ⟨row2319, checked2319⟩
  | ⟨10, _⟩ => ⟨row2320, checked2320⟩
  | ⟨11, _⟩ => ⟨row2321, checked2321⟩
  | ⟨12, _⟩ => ⟨row2322, checked2322⟩
  | ⟨13, _⟩ => ⟨row2323, checked2323⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step15.Projection
