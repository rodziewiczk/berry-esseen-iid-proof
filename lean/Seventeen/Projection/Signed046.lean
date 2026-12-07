module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row644 : ProjectionRecord :=
  ⟨.defect,
    [⟨(179207/625000), (815829/625000), (11712283/10000000)⟩],
    .empty⟩

theorem checked644 : row644.check Seed.band01.val.rho (Seed.band01.val.signs[14]'(by decide +kernel)) 0 := by decide +kernel

def row645 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2852793/10000000), (6485223/5000000), (11765533/10000000)⟩],
    .empty⟩

theorem checked645 : row645.check Seed.band01.val.rho (Seed.band01.val.signs[14]'(by decide +kernel)) 1 := by decide +kernel

def row646 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2821897/10000000), (12804911/10000000), (11814261/10000000)⟩],
    .empty⟩

theorem checked646 : row646.check Seed.band01.val.rho (Seed.band01.val.signs[14]'(by decide +kernel)) 2 := by decide +kernel

def row647 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2790959/10000000), (3159719/2500000), (2964617/2500000)⟩],
    .empty⟩

theorem checked647 : row647.check Seed.band01.val.rho (Seed.band01.val.signs[14]'(by decide +kernel)) 3 := by decide +kernel

def row648 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1380001/5000000), (6236189/5000000), (148727/125000)⟩],
    .empty⟩

theorem checked648 : row648.check Seed.band01.val.rho (Seed.band01.val.signs[14]'(by decide +kernel)) 4 := by decide +kernel

def row649 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2729047/10000000), (3076363/2500000), (5966673/5000000)⟩],
    .empty⟩

theorem checked649 : row649.check Seed.band01.val.rho (Seed.band01.val.signs[14]'(by decide +kernel)) 5 := by decide +kernel

def row650 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2698117/10000000), (1517267/1250000), (299101/250000)⟩],
    .empty⟩

theorem checked650 : row650.check Seed.band01.val.rho (Seed.band01.val.signs[14]'(by decide +kernel)) 6 := by decide +kernel

def row651 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2678377/10000000), (5985233/5000000), (11990257/10000000)⟩],
    .empty⟩

theorem checked651 : row651.check Seed.band01.val.rho (Seed.band01.val.signs[14]'(by decide +kernel)) 7 := by decide +kernel

def row652 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2682399/10000000), (11802479/10000000), (6006009/5000000)⟩],
    .empty⟩

theorem checked652 : row652.check Seed.band01.val.rho (Seed.band01.val.signs[14]'(by decide +kernel)) 8 := by decide +kernel

def row653 : ProjectionRecord :=
  ⟨.defect,
    [⟨(671419/2500000), (5817107/5000000), (2405869/2000000)⟩],
    .empty⟩

theorem checked653 : row653.check Seed.band01.val.rho (Seed.band01.val.signs[14]'(by decide +kernel)) 9 := by decide +kernel

def row654 : ProjectionRecord :=
  ⟨.defect,
    [⟨(538207/2000000), (11473269/10000000), (12046941/10000000)⟩,
     ⟨(831181/5000000), (5850129/10000000), (1379063/2000000)⟩],
    .empty⟩

theorem checked654 : row654.check Seed.band01.val.rho (Seed.band01.val.signs[14]'(by decide +kernel)) 10 := by decide +kernel

def row655 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2714153/10000000), (2273953/2000000), (2424293/2000000)⟩,
     ⟨(1674941/10000000), (5789443/10000000), (346087/500000)⟩],
    .empty⟩

theorem checked655 : row655.check Seed.band01.val.rho (Seed.band01.val.signs[14]'(by decide +kernel)) 11 := by decide +kernel

def row656 : ProjectionRecord :=
  ⟨.defect,
    [⟨(547569/2000000), (11280443/10000000), (6105307/5000000)⟩,
     ⟨(843687/5000000), (716111/1250000), (6947487/10000000)⟩],
    .empty⟩

theorem checked656 : row656.check Seed.band01.val.rho (Seed.band01.val.signs[14]'(by decide +kernel)) 12 := by decide +kernel

def row657 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(1372459/5000000), (2797339/2500000), (3053697/2500000)⟩],
    .empty⟩

theorem checked657 : row657.check Seed.band01.val.rho (Seed.band01.val.signs[14]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed046 : SignedCertificate Seed.band01.val.rho
    (Seed.band01.val.signs[14]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row644, checked644⟩
  | ⟨1, _⟩ => ⟨row645, checked645⟩
  | ⟨2, _⟩ => ⟨row646, checked646⟩
  | ⟨3, _⟩ => ⟨row647, checked647⟩
  | ⟨4, _⟩ => ⟨row648, checked648⟩
  | ⟨5, _⟩ => ⟨row649, checked649⟩
  | ⟨6, _⟩ => ⟨row650, checked650⟩
  | ⟨7, _⟩ => ⟨row651, checked651⟩
  | ⟨8, _⟩ => ⟨row652, checked652⟩
  | ⟨9, _⟩ => ⟨row653, checked653⟩
  | ⟨10, _⟩ => ⟨row654, checked654⟩
  | ⟨11, _⟩ => ⟨row655, checked655⟩
  | ⟨12, _⟩ => ⟨row656, checked656⟩
  | ⟨13, _⟩ => ⟨row657, checked657⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Seventeen.Projection
