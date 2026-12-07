module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row56 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1905341/5000000), (3099353/2500000), (15305671/10000000)⟩],
    .empty⟩

theorem checked56 : row56.check Seed.band00.val.rho (Seed.band00.val.signs[4]'(by decide +kernel)) 0 := by decide +kernel

def row57 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1906249/5000000), (6194307/5000000), (7654087/5000000)⟩],
    .empty⟩

theorem checked57 : row57.check Seed.band00.val.rho (Seed.band00.val.signs[4]'(by decide +kernel)) 1 := by decide +kernel

def row58 : ProjectionRecord :=
  ⟨.defect,
    [⟨(953551/2500000), (309483/250000), (478441/312500)⟩],
    .empty⟩

theorem checked58 : row58.check Seed.band00.val.rho (Seed.band00.val.signs[4]'(by decide +kernel)) 2 := by decide +kernel

def row59 : ProjectionRecord :=
  ⟨.defect,
    [⟨(19079/50000), (12326249/10000000), (7655743/5000000)⟩],
    .empty⟩

theorem checked59 : row59.check Seed.band00.val.rho (Seed.band00.val.signs[4]'(by decide +kernel)) 3 := by decide +kernel

def row60 : ProjectionRecord :=
  ⟨.defect,
    [⟨(954321/2500000), (6134709/5000000), (7656149/5000000)⟩],
    .empty⟩

theorem checked60 : row60.check Seed.band00.val.rho (Seed.band00.val.signs[4]'(by decide +kernel)) 4 := by decide +kernel

def row61 : ProjectionRecord :=
  ⟨.defect,
    [⟨(119333/312500), (12212611/10000000), (15312551/10000000)⟩],
    .empty⟩

theorem checked61 : row61.check Seed.band00.val.rho (Seed.band00.val.signs[4]'(by decide +kernel)) 5 := by decide +kernel

def row62 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1909957/5000000), (3038957/2500000), (7656123/5000000)⟩],
    .empty⟩

theorem checked62 : row62.check Seed.band00.val.rho (Seed.band00.val.signs[4]'(by decide +kernel)) 6 := by decide +kernel

def row63 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1910529/5000000), (94524/78125), (3062277/2000000)⟩],
    .empty⟩

theorem checked63 : row63.check Seed.band00.val.rho (Seed.band00.val.signs[4]'(by decide +kernel)) 7 := by decide +kernel

def row64 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3822087/10000000), (6021171/5000000), (1530997/1000000)⟩],
    .empty⟩

theorem checked64 : row64.check Seed.band00.val.rho (Seed.band00.val.signs[4]'(by decide +kernel)) 8 := by decide +kernel

def row65 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3823001/10000000), (5992821/5000000), (15308003/10000000)⟩],
    .empty⟩

theorem checked65 : row65.check Seed.band00.val.rho (Seed.band00.val.signs[4]'(by decide +kernel)) 9 := by decide +kernel

def row66 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1911899/5000000), (2982243/2500000), (7652743/5000000)⟩,
     ⟨(2798019/10000000), (7160667/10000000), (932163/1000000)⟩],
    .empty⟩

theorem checked66 : row66.check Seed.band00.val.rho (Seed.band00.val.signs[4]'(by decide +kernel)) 10 := by decide +kernel

def row67 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1911617/5000000), (5936167/5000000), (3059303/2000000)⟩,
     ⟨(1397749/5000000), (891017/1250000), (1862773/2000000)⟩],
    .empty⟩

theorem checked67 : row67.check Seed.band00.val.rho (Seed.band00.val.signs[4]'(by decide +kernel)) 11 := by decide +kernel

def row68 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3811989/10000000), (1181573/1000000), (15236793/10000000)⟩,
     ⟨(2787967/10000000), (886773/1250000), (9274609/10000000)⟩],
    .empty⟩

theorem checked68 : row68.check Seed.band00.val.rho (Seed.band00.val.signs[4]'(by decide +kernel)) 12 := by decide +kernel

def row69 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3800637/10000000), (293979/250000), (7588283/5000000)⟩,
     ⟨(21722/78125), (7060237/10000000), (9235093/10000000)⟩],
    .empty⟩

theorem checked69 : row69.check Seed.band00.val.rho (Seed.band00.val.signs[4]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed004 : SignedCertificate Seed.band00.val.rho
    (Seed.band00.val.signs[4]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row56, checked56⟩
  | ⟨1, _⟩ => ⟨row57, checked57⟩
  | ⟨2, _⟩ => ⟨row58, checked58⟩
  | ⟨3, _⟩ => ⟨row59, checked59⟩
  | ⟨4, _⟩ => ⟨row60, checked60⟩
  | ⟨5, _⟩ => ⟨row61, checked61⟩
  | ⟨6, _⟩ => ⟨row62, checked62⟩
  | ⟨7, _⟩ => ⟨row63, checked63⟩
  | ⟨8, _⟩ => ⟨row64, checked64⟩
  | ⟨9, _⟩ => ⟨row65, checked65⟩
  | ⟨10, _⟩ => ⟨row66, checked66⟩
  | ⟨11, _⟩ => ⟨row67, checked67⟩
  | ⟨12, _⟩ => ⟨row68, checked68⟩
  | ⟨13, _⟩ => ⟨row69, checked69⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Seventeen.Projection
