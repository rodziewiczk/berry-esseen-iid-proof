module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row952 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3649207/5000000), (14551651/10000000), (22086677/10000000)⟩],
    .empty⟩

theorem checked952 : row952.check Seed.band02.val.rho (Seed.band02.val.signs[4]'(by decide +kernel)) 0 := by decide +kernel

def row953 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3635721/5000000), (14464777/10000000), (22017177/10000000)⟩],
    .empty⟩

theorem checked953 : row953.check Seed.band02.val.rho (Seed.band02.val.signs[4]'(by decide +kernel)) 1 := by decide +kernel

def row954 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1454877/2000000), (14326413/10000000), (2747097/1250000)⟩],
    .empty⟩

theorem checked954 : row954.check Seed.band02.val.rho (Seed.band02.val.signs[4]'(by decide +kernel)) 2 := by decide +kernel

def row955 : ProjectionRecord :=
  ⟨.defect,
    [⟨(113689/156250), (7094121/5000000), (342703/156250)⟩],
    .empty⟩

theorem checked955 : row955.check Seed.band02.val.rho (Seed.band02.val.signs[4]'(by decide +kernel)) 3 := by decide +kernel

def row956 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3638287/5000000), (7025141/5000000), (21885871/10000000)⟩],
    .empty⟩

theorem checked956 : row956.check Seed.band02.val.rho (Seed.band02.val.signs[4]'(by decide +kernel)) 4 := by decide +kernel

def row957 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3626933/5000000), (13886211/10000000), (21812809/10000000)⟩],
    .empty⟩

theorem checked957 : row957.check Seed.band02.val.rho (Seed.band02.val.signs[4]'(by decide +kernel)) 5 := by decide +kernel

def row958 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11603/16000), (859297/625000), (2175921/1000000)⟩],
    .empty⟩

theorem checked958 : row958.check Seed.band02.val.rho (Seed.band02.val.signs[4]'(by decide +kernel)) 6 := by decide +kernel

def row959 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7248651/10000000), (6805777/5000000), (21702411/10000000)⟩],
    .empty⟩

theorem checked959 : row959.check Seed.band02.val.rho (Seed.band02.val.signs[4]'(by decide +kernel)) 7 := by decide +kernel

def row960 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1811049/2500000), (6737729/5000000), (10821229/5000000)⟩],
    .empty⟩

theorem checked960 : row960.check Seed.band02.val.rho (Seed.band02.val.signs[4]'(by decide +kernel)) 8 := by decide +kernel

def row961 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7208861/10000000), (6655233/5000000), (1077451/500000)⟩],
    .empty⟩

theorem checked961 : row961.check Seed.band02.val.rho (Seed.band02.val.signs[4]'(by decide +kernel)) 9 := by decide +kernel

def row962 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3600979/5000000), (13179773/10000000), (10741479/5000000)⟩],
    .empty⟩

theorem checked962 : row962.check Seed.band02.val.rho (Seed.band02.val.signs[4]'(by decide +kernel)) 10 := by decide +kernel

def row963 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3596919/5000000), (815583/625000), (10706937/5000000)⟩],
    .empty⟩

theorem checked963 : row963.check Seed.band02.val.rho (Seed.band02.val.signs[4]'(by decide +kernel)) 11 := by decide +kernel

def row964 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1788087/2500000), (257889/200000), (2660981/1250000)⟩],
    .empty⟩

theorem checked964 : row964.check Seed.band02.val.rho (Seed.band02.val.signs[4]'(by decide +kernel)) 12 := by decide +kernel

def row965 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7087029/10000000), (12764581/10000000), (21047141/10000000)⟩],
    .empty⟩

theorem checked965 : row965.check Seed.band02.val.rho (Seed.band02.val.signs[4]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed068 : SignedCertificate Seed.band02.val.rho
    (Seed.band02.val.signs[4]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row952, checked952⟩
  | ⟨1, _⟩ => ⟨row953, checked953⟩
  | ⟨2, _⟩ => ⟨row954, checked954⟩
  | ⟨3, _⟩ => ⟨row955, checked955⟩
  | ⟨4, _⟩ => ⟨row956, checked956⟩
  | ⟨5, _⟩ => ⟨row957, checked957⟩
  | ⟨6, _⟩ => ⟨row958, checked958⟩
  | ⟨7, _⟩ => ⟨row959, checked959⟩
  | ⟨8, _⟩ => ⟨row960, checked960⟩
  | ⟨9, _⟩ => ⟨row961, checked961⟩
  | ⟨10, _⟩ => ⟨row962, checked962⟩
  | ⟨11, _⟩ => ⟨row963, checked963⟩
  | ⟨12, _⟩ => ⟨row964, checked964⟩
  | ⟨13, _⟩ => ⟨row965, checked965⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step16.Projection
