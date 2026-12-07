module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row504 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6237509/10000000), (1374077/1000000), (4789989/2500000)⟩],
    .empty⟩

theorem checked504 : row504.check Seed.band01.val.rho (Seed.band01.val.signs[4]'(by decide +kernel)) 0 := by decide +kernel

def row505 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6241831/10000000), (13722167/10000000), (19149303/10000000)⟩],
    .empty⟩

theorem checked505 : row505.check Seed.band01.val.rho (Seed.band01.val.signs[4]'(by decide +kernel)) 1 := by decide +kernel

def row506 : ProjectionRecord :=
  ⟨.defect,
    [⟨(624563/1000000), (13634261/10000000), (9568467/5000000)⟩],
    .empty⟩

theorem checked506 : row506.check Seed.band01.val.rho (Seed.band01.val.signs[4]'(by decide +kernel)) 2 := by decide +kernel

def row507 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3124451/5000000), (2706921/2000000), (3824573/2000000)⟩],
    .empty⟩

theorem checked507 : row507.check Seed.band01.val.rho (Seed.band01.val.signs[4]'(by decide +kernel)) 3 := by decide +kernel

def row508 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3113763/5000000), (2681131/2000000), (9540499/5000000)⟩],
    .empty⟩

theorem checked508 : row508.check Seed.band01.val.rho (Seed.band01.val.signs[4]'(by decide +kernel)) 4 := by decide +kernel

def row509 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1245947/2000000), (13306239/10000000), (9531811/5000000)⟩,
     ⟨(90241/200000), (8461337/10000000), (5792641/5000000)⟩],
    .empty⟩

theorem checked509 : row509.check Seed.band01.val.rho (Seed.band01.val.signs[4]'(by decide +kernel)) 5 := by decide +kernel

def row510 : ProjectionRecord :=
  ⟨.defect,
    [⟨(389463/625000), (13206949/10000000), (9522293/5000000)⟩,
     ⟨(4515853/10000000), (8402873/10000000), (11606359/10000000)⟩],
    .empty⟩

theorem checked510 : row510.check Seed.band01.val.rho (Seed.band01.val.signs[4]'(by decide +kernel)) 6 := by decide +kernel

def row511 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3116271/5000000), (13107789/10000000), (19023903/10000000)⟩,
     ⟨(1129869/2500000), (2086081/2500000), (11626287/10000000)⟩],
    .empty⟩

theorem checked511 : row511.check Seed.band01.val.rho (Seed.band01.val.signs[4]'(by decide +kernel)) 7 := by decide +kernel

def row512 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6233137/10000000), (13008767/10000000), (1900159/1000000)⟩,
     ⟨(4515891/10000000), (4142849/5000000), (5806523/5000000)⟩],
    .empty⟩

theorem checked512 : row512.check Seed.band01.val.rho (Seed.band01.val.signs[4]'(by decide +kernel)) 8 := by decide +kernel

def row513 : ProjectionRecord :=
  ⟨.defect,
    [⟨(623319/1000000), (12909889/10000000), (9488829/5000000)⟩,
     ⟨(564007/1250000), (2056751/2500000), (5799411/5000000)⟩],
    .empty⟩

theorem checked513 : row513.check Seed.band01.val.rho (Seed.band01.val.signs[4]'(by decide +kernel)) 9 := by decide +kernel

def row514 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3100763/5000000), (20437/16000), (472967/250000)⟩,
     ⟨(4505513/10000000), (510253/625000), (1446889/1250000)⟩],
    .empty⟩

theorem checked514 : row514.check Seed.band01.val.rho (Seed.band01.val.signs[4]'(by decide +kernel)) 10 := by decide +kernel

def row515 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6200491/10000000), (12675877/10000000), (3778323/2000000)⟩,
     ⟨(90023/200000), (8105263/10000000), (722431/625000)⟩],
    .empty⟩

theorem checked515 : row515.check Seed.band01.val.rho (Seed.band01.val.signs[4]'(by decide +kernel)) 11 := by decide +kernel

def row516 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3093453/5000000), (2516333/2000000), (18823507/10000000)⟩,
     ⟨(1122579/2500000), (8044759/10000000), (11513851/10000000)⟩],
    .empty⟩

theorem checked516 : row516.check Seed.band01.val.rho (Seed.band01.val.signs[4]'(by decide +kernel)) 12 := by decide +kernel

def row517 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6151467/10000000), (6243791/5000000), (9341793/5000000)⟩,
     ⟨(892759/2000000), (7976833/10000000), (11412633/10000000)⟩],
    .empty⟩

theorem checked517 : row517.check Seed.band01.val.rho (Seed.band01.val.signs[4]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed036 : SignedCertificate Seed.band01.val.rho
    (Seed.band01.val.signs[4]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row504, checked504⟩
  | ⟨1, _⟩ => ⟨row505, checked505⟩
  | ⟨2, _⟩ => ⟨row506, checked506⟩
  | ⟨3, _⟩ => ⟨row507, checked507⟩
  | ⟨4, _⟩ => ⟨row508, checked508⟩
  | ⟨5, _⟩ => ⟨row509, checked509⟩
  | ⟨6, _⟩ => ⟨row510, checked510⟩
  | ⟨7, _⟩ => ⟨row511, checked511⟩
  | ⟨8, _⟩ => ⟨row512, checked512⟩
  | ⟨9, _⟩ => ⟨row513, checked513⟩
  | ⟨10, _⟩ => ⟨row514, checked514⟩
  | ⟨11, _⟩ => ⟨row515, checked515⟩
  | ⟨12, _⟩ => ⟨row516, checked516⟩
  | ⟨13, _⟩ => ⟨row517, checked517⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step15.Projection
