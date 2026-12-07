module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row686 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1371099/5000000), (13346231/10000000), (10342227/10000000)⟩],
    .empty⟩

theorem checked686 : row686.check Seed.band01.val.rho (Seed.band01.val.signs[17]'(by decide +kernel)) 0 := by decide +kernel

def row687 : ProjectionRecord :=
  ⟨.defect,
    [⟨(272907/1000000), (6634801/5000000), (10400633/10000000)⟩],
    .empty⟩

theorem checked687 : row687.check Seed.band01.val.rho (Seed.band01.val.signs[17]'(by decide +kernel)) 1 := by decide +kernel

def row688 : ProjectionRecord :=
  ⟨.defect,
    [⟨(53959/200000), (6553021/5000000), (10455149/10000000)⟩],
    .empty⟩

theorem checked688 : row688.check Seed.band01.val.rho (Seed.band01.val.signs[17]'(by decide +kernel)) 2 := by decide +kernel

def row689 : ProjectionRecord :=
  ⟨.defect,
    [⟨(266707/1000000), (12943493/10000000), (5252883/5000000)⟩],
    .empty⟩

theorem checked689 : row689.check Seed.band01.val.rho (Seed.band01.val.signs[17]'(by decide +kernel)) 3 := by decide +kernel

def row690 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1326553/5000000), (2565609/2000000), (10593981/10000000)⟩,
     ⟨(189917/1250000), (3289/5000), (6252703/10000000)⟩],
    .empty⟩

theorem checked690 : row690.check Seed.band01.val.rho (Seed.band01.val.signs[17]'(by decide +kernel)) 4 := by decide +kernel

def row691 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2643761/10000000), (3187687/2500000), (5355389/5000000)⟩,
     ⟨(380231/2500000), (1302761/2000000), (6362823/10000000)⟩],
    .empty⟩

theorem checked691 : row691.check Seed.band01.val.rho (Seed.band01.val.signs[17]'(by decide +kernel)) 5 := by decide +kernel

def row692 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1317059/5000000), (12671279/10000000), (169127/156250)⟩,
     ⟨(761321/5000000), (3224559/5000000), (3218499/5000000)⟩],
    .empty⟩

theorem checked692 : row692.check Seed.band01.val.rho (Seed.band01.val.signs[17]'(by decide +kernel)) 6 := by decide +kernel

def row693 : ProjectionRecord :=
  ⟨.defect,
    [⟨(13121/50000), (503587/400000), (1093397/1000000)⟩,
     ⟨(47979/312500), (398999/625000), (6507371/10000000)⟩],
    .empty⟩

theorem checked693 : row693.check Seed.band01.val.rho (Seed.band01.val.signs[17]'(by decide +kernel)) 7 := by decide +kernel

def row694 : ProjectionRecord :=
  ⟨.defect,
    [⟨(261403/1000000), (1250597/1000000), (2760061/2500000)⟩,
     ⟨(1551609/10000000), (6318443/10000000), (6576207/10000000)⟩],
    .empty⟩

theorem checked694 : row694.check Seed.band01.val.rho (Seed.band01.val.signs[17]'(by decide +kernel)) 8 := by decide +kernel

def row695 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2603633/10000000), (12420203/10000000), (2228613/2000000)⟩,
     ⟨(391349/2500000), (6252539/10000000), (413803/625000)⟩],
    .empty⟩

theorem checked695 : row695.check Seed.band01.val.rho (Seed.band01.val.signs[17]'(by decide +kernel)) 9 := by decide +kernel

def row696 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2593033/10000000), (3083103/2500000), (562337/500000)⟩,
     ⟨(788541/5000000), (6186313/10000000), (1329301/2000000)⟩],
    .empty⟩

theorem checked696 : row696.check Seed.band01.val.rho (Seed.band01.val.signs[17]'(by decide +kernel)) 10 := by decide +kernel

def row697 : ProjectionRecord :=
  ⟨.defect,
    [⟨(161391/625000), (6121319/5000000), (2836629/2500000)⟩,
     ⟨(1588501/10000000), (6119809/10000000), (6669951/10000000)⟩],
    .empty⟩

theorem checked697 : row697.check Seed.band01.val.rho (Seed.band01.val.signs[17]'(by decide +kernel)) 11 := by decide +kernel

def row698 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2571327/10000000), (303773/250000), (5721173/5000000)⟩,
     ⟨(319929/2000000), (6053067/10000000), (3345593/5000000)⟩],
    .empty⟩

theorem checked698 : row698.check Seed.band01.val.rho (Seed.band01.val.signs[17]'(by decide +kernel)) 12 := by decide +kernel

def row699 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(2560273/10000000), (6028651/5000000), (5730157/5000000)⟩,
     ⟨(200233/1250000), (598613/1000000), (6637599/10000000)⟩],
    .empty⟩

theorem checked699 : row699.check Seed.band01.val.rho (Seed.band01.val.signs[17]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed049 : SignedCertificate Seed.band01.val.rho
    (Seed.band01.val.signs[17]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row686, checked686⟩
  | ⟨1, _⟩ => ⟨row687, checked687⟩
  | ⟨2, _⟩ => ⟨row688, checked688⟩
  | ⟨3, _⟩ => ⟨row689, checked689⟩
  | ⟨4, _⟩ => ⟨row690, checked690⟩
  | ⟨5, _⟩ => ⟨row691, checked691⟩
  | ⟨6, _⟩ => ⟨row692, checked692⟩
  | ⟨7, _⟩ => ⟨row693, checked693⟩
  | ⟨8, _⟩ => ⟨row694, checked694⟩
  | ⟨9, _⟩ => ⟨row695, checked695⟩
  | ⟨10, _⟩ => ⟨row696, checked696⟩
  | ⟨11, _⟩ => ⟨row697, checked697⟩
  | ⟨12, _⟩ => ⟨row698, checked698⟩
  | ⟨13, _⟩ => ⟨row699, checked699⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Eighteen.Projection
