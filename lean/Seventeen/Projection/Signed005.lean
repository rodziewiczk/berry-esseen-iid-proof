module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row70 : ProjectionRecord :=
  ⟨.defect,
    [⟨(906821/2500000), (1238937/1000000), (7400903/5000000)⟩],
    .empty⟩

theorem checked70 : row70.check Seed.band00.val.rho (Seed.band00.val.signs[5]'(by decide +kernel)) 0 := by decide +kernel

def row71 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3629247/10000000), (12379373/10000000), (3701457/2500000)⟩],
    .empty⟩

theorem checked71 : row71.check Seed.band00.val.rho (Seed.band00.val.signs[5]'(by decide +kernel)) 1 := by decide +kernel

def row72 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3631081/10000000), (3088653/2500000), (231393/156250)⟩],
    .empty⟩

theorem checked72 : row72.check Seed.band00.val.rho (Seed.band00.val.signs[5]'(by decide +kernel)) 2 := by decide +kernel

def row73 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3632783/10000000), (3072771/2500000), (14811781/10000000)⟩],
    .empty⟩

theorem checked73 : row73.check Seed.band00.val.rho (Seed.band00.val.signs[5]'(by decide +kernel)) 3 := by decide +kernel

def row74 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1817177/5000000), (12227581/10000000), (14813717/10000000)⟩],
    .empty⟩

theorem checked74 : row74.check Seed.band00.val.rho (Seed.band00.val.signs[5]'(by decide +kernel)) 4 := by decide +kernel

def row75 : ProjectionRecord :=
  ⟨.defect,
    [⟨(363579/1000000), (6082053/5000000), (7407481/5000000)⟩],
    .empty⟩

theorem checked75 : row75.check Seed.band00.val.rho (Seed.band00.val.signs[5]'(by decide +kernel)) 5 := by decide +kernel

def row76 : ProjectionRecord :=
  ⟨.defect,
    [⟨(909273/2500000), (12100659/10000000), (14815519/10000000)⟩],
    .empty⟩

theorem checked76 : row76.check Seed.band00.val.rho (Seed.band00.val.signs[5]'(by decide +kernel)) 6 := by decide +kernel

def row77 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3638257/10000000), (3009311/2500000), (14815391/10000000)⟩],
    .empty⟩

theorem checked77 : row77.check Seed.band00.val.rho (Seed.band00.val.signs[5]'(by decide +kernel)) 7 := by decide +kernel

def row78 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1819643/5000000), (5986931/5000000), (14814579/10000000)⟩],
    .empty⟩

theorem checked78 : row78.check Seed.band00.val.rho (Seed.band00.val.signs[5]'(by decide +kernel)) 8 := by decide +kernel

def row79 : ProjectionRecord :=
  ⟨.defect,
    [⟨(227511/625000), (5955257/5000000), (462909/312500)⟩,
     ⟨(2647737/10000000), (704897/1000000), (9019437/10000000)⟩],
    .empty⟩

theorem checked79 : row79.check Seed.band00.val.rho (Seed.band00.val.signs[5]'(by decide +kernel)) 9 := by decide +kernel

def row80 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1820463/5000000), (2961801/2500000), (7405459/5000000)⟩,
     ⟨(33069/125000), (876607/1250000), (450751/500000)⟩],
    .empty⟩

theorem checked80 : row80.check Seed.band00.val.rho (Seed.band00.val.signs[5]'(by decide +kernel)) 10 := by decide +kernel

def row81 : ProjectionRecord :=
  ⟨.defect,
    [⟨(56899/156250), (11783933/10000000), (7404037/5000000)⟩,
     ⟨(1321621/5000000), (6976721/10000000), (1126283/1250000)⟩],
    .empty⟩

theorem checked81 : row81.check Seed.band00.val.rho (Seed.band00.val.signs[5]'(by decide +kernel)) 11 := by decide +kernel

def row82 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1816379/5000000), (11720703/10000000), (3689899/2500000)⟩,
     ⟨(659143/2500000), (867419/1250000), (561079/625000)⟩],
    .empty⟩

theorem checked82 : row82.check Seed.band00.val.rho (Seed.band00.val.signs[5]'(by decide +kernel)) 12 := by decide +kernel

def row83 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1810189/5000000), (2914379/2500000), (7346801/5000000)⟩,
     ⟨(328531/1250000), (1725383/2500000), (4466731/5000000)⟩],
    .empty⟩

theorem checked83 : row83.check Seed.band00.val.rho (Seed.band00.val.signs[5]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed005 : SignedCertificate Seed.band00.val.rho
    (Seed.band00.val.signs[5]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row70, checked70⟩
  | ⟨1, _⟩ => ⟨row71, checked71⟩
  | ⟨2, _⟩ => ⟨row72, checked72⟩
  | ⟨3, _⟩ => ⟨row73, checked73⟩
  | ⟨4, _⟩ => ⟨row74, checked74⟩
  | ⟨5, _⟩ => ⟨row75, checked75⟩
  | ⟨6, _⟩ => ⟨row76, checked76⟩
  | ⟨7, _⟩ => ⟨row77, checked77⟩
  | ⟨8, _⟩ => ⟨row78, checked78⟩
  | ⟨9, _⟩ => ⟨row79, checked79⟩
  | ⟨10, _⟩ => ⟨row80, checked80⟩
  | ⟨11, _⟩ => ⟨row81, checked81⟩
  | ⟨12, _⟩ => ⟨row82, checked82⟩
  | ⟨13, _⟩ => ⟨row83, checked83⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Seventeen.Projection
