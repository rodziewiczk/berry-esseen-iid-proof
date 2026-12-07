module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row3752 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5285417/5000000), (989973/500000), (1175787/500000)⟩],
    .empty⟩

theorem checked3752 : row3752.check Seed.band08.val.rho (Seed.band08.val.signs[12]'(by decide +kernel)) 0 := by decide +kernel

def row3753 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10721537/10000000), (4837489/2500000), (4725159/2000000)⟩],
    .empty⟩

theorem checked3753 : row3753.check Seed.band08.val.rho (Seed.band08.val.signs[12]'(by decide +kernel)) 1 := by decide +kernel

def row3754 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10852597/10000000), (9417317/5000000), (23685103/10000000)⟩],
    .empty⟩

theorem checked3754 : row3754.check Seed.band08.val.rho (Seed.band08.val.signs[12]'(by decide +kernel)) 2 := by decide +kernel

def row3755 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10962581/10000000), (1831367/1000000), (11847871/5000000)⟩],
    .empty⟩

theorem checked3755 : row3755.check Seed.band08.val.rho (Seed.band08.val.signs[12]'(by decide +kernel)) 3 := by decide +kernel

def row3756 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1381299/1250000), (17788039/10000000), (23659799/10000000)⟩],
    .empty⟩

theorem checked3756 : row3756.check Seed.band08.val.rho (Seed.band08.val.signs[12]'(by decide +kernel)) 4 := by decide +kernel

def row3757 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5557619/5000000), (8629353/5000000), (2947419/1250000)⟩],
    .empty⟩

theorem checked3757 : row3757.check Seed.band08.val.rho (Seed.band08.val.signs[12]'(by decide +kernel)) 5 := by decide +kernel

def row3758 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5559043/5000000), (16695541/10000000), (23429623/10000000)⟩],
    .empty⟩

theorem checked3758 : row3758.check Seed.band08.val.rho (Seed.band08.val.signs[12]'(by decide +kernel)) 6 := by decide +kernel

def row3759 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5567857/5000000), (2020213/1250000), (5816637/2500000)⟩],
    .empty⟩

theorem checked3759 : row3759.check Seed.band08.val.rho (Seed.band08.val.signs[12]'(by decide +kernel)) 7 := by decide +kernel

def row3760 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11091381/10000000), (15596191/10000000), (11519403/5000000)⟩],
    .empty⟩

theorem checked3760 : row3760.check Seed.band08.val.rho (Seed.band08.val.signs[12]'(by decide +kernel)) 8 := by decide +kernel

def row3761 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11020041/10000000), (601487/400000), (22772467/10000000)⟩],
    .empty⟩

theorem checked3761 : row3761.check Seed.band08.val.rho (Seed.band08.val.signs[12]'(by decide +kernel)) 9 := by decide +kernel

def row3762 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2185917/2000000), (14492507/10000000), (11237207/5000000)⟩,
     ⟨(162407/250000), (8630521/10000000), (3268831/2500000)⟩],
    .empty⟩

theorem checked3762 : row3762.check Seed.band08.val.rho (Seed.band08.val.signs[12]'(by decide +kernel)) 10 := by decide +kernel

def row3763 : ProjectionRecord :=
  ⟨.defect,
    [⟨(217169/200000), (1399731/1000000), (11092741/5000000)⟩,
     ⟨(10321/16000), (4163131/5000000), (12857489/10000000)⟩],
    .empty⟩

theorem checked3763 : row3763.check Seed.band08.val.rho (Seed.band08.val.signs[12]'(by decide +kernel)) 11 := by decide +kernel

def row3764 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(10829039/10000000), (13636367/10000000), (4435539/2000000)⟩],
    .empty⟩

theorem checked3764 : row3764.check Seed.band08.val.rho (Seed.band08.val.signs[12]'(by decide +kernel)) 12 := by decide +kernel

def row3765 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(5318661/5000000), (664439/500000), (682061/312500)⟩],
    .empty⟩

theorem checked3765 : row3765.check Seed.band08.val.rho (Seed.band08.val.signs[12]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed268 : SignedCertificate Seed.band08.val.rho
    (Seed.band08.val.signs[12]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row3752, checked3752⟩
  | ⟨1, _⟩ => ⟨row3753, checked3753⟩
  | ⟨2, _⟩ => ⟨row3754, checked3754⟩
  | ⟨3, _⟩ => ⟨row3755, checked3755⟩
  | ⟨4, _⟩ => ⟨row3756, checked3756⟩
  | ⟨5, _⟩ => ⟨row3757, checked3757⟩
  | ⟨6, _⟩ => ⟨row3758, checked3758⟩
  | ⟨7, _⟩ => ⟨row3759, checked3759⟩
  | ⟨8, _⟩ => ⟨row3760, checked3760⟩
  | ⟨9, _⟩ => ⟨row3761, checked3761⟩
  | ⟨10, _⟩ => ⟨row3762, checked3762⟩
  | ⟨11, _⟩ => ⟨row3763, checked3763⟩
  | ⟨12, _⟩ => ⟨row3764, checked3764⟩
  | ⟨13, _⟩ => ⟨row3765, checked3765⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step15.Projection
