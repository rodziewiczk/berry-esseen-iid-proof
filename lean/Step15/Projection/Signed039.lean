module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row546 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2647129/5000000), (1381327/1000000), (17043091/10000000)⟩],
    .empty⟩

theorem checked546 : row546.check Seed.band01.val.rho (Seed.band01.val.signs[7]'(by decide +kernel)) 0 := by decide +kernel

def row547 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1325389/2500000), (2751783/2000000), (17046867/10000000)⟩],
    .empty⟩

theorem checked547 : row547.check Seed.band01.val.rho (Seed.band01.val.signs[7]'(by decide +kernel)) 1 := by decide +kernel

def row548 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2637731/5000000), (2716933/2000000), (17009841/10000000)⟩],
    .empty⟩

theorem checked548 : row548.check Seed.band01.val.rho (Seed.band01.val.signs[7]'(by decide +kernel)) 2 := by decide +kernel

def row549 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1320303/2500000), (13451559/10000000), (3401551/2000000)⟩],
    .empty⟩

theorem checked549 : row549.check Seed.band01.val.rho (Seed.band01.val.signs[7]'(by decide +kernel)) 3 := by decide +kernel

def row550 : ProjectionRecord :=
  ⟨.defect,
    [⟨(528617/1000000), (83241/62500), (17002719/10000000)⟩],
    .empty⟩

theorem checked550 : row550.check Seed.band01.val.rho (Seed.band01.val.signs[7]'(by decide +kernel)) 4 := by decide +kernel

def row551 : ProjectionRecord :=
  ⟨.defect,
    [⟨(211613/400000), (13185683/10000000), (8497379/5000000)⟩,
     ⟨(3725427/10000000), (397963/500000), (10207701/10000000)⟩],
    .empty⟩

theorem checked551 : row551.check Seed.band01.val.rho (Seed.band01.val.signs[7]'(by decide +kernel)) 5 := by decide +kernel

def row552 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5293667/10000000), (815809/625000), (16983901/10000000)⟩,
     ⟨(745753/2000000), (123157/156250), (10237333/10000000)⟩],
    .empty⟩

theorem checked552 : row552.check Seed.band01.val.rho (Seed.band01.val.signs[7]'(by decide +kernel)) 6 := by decide +kernel

def row553 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2648093/5000000), (323009/250000), (678807/400000)⟩,
     ⟨(1865987/5000000), (312187/400000), (10265683/10000000)⟩],
    .empty⟩

theorem checked553 : row553.check Seed.band01.val.rho (Seed.band01.val.signs[7]'(by decide +kernel)) 7 := by decide +kernel

def row554 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1324469/2500000), (2557589/2000000), (2119201/1250000)⟩,
     ⟨(3726901/10000000), (193179/250000), (2563047/2500000)⟩],
    .empty⟩

theorem checked554 : row554.check Seed.band01.val.rho (Seed.band01.val.signs[7]'(by decide +kernel)) 8 := by decide +kernel

def row555 : ProjectionRecord :=
  ⟨.defect,
    [⟨(527461/1000000), (6312597/5000000), (16906731/10000000)⟩,
     ⟨(744073/2000000), (7647111/10000000), (10231199/10000000)⟩],
    .empty⟩

theorem checked555 : row555.check Seed.band01.val.rho (Seed.band01.val.signs[7]'(by decide +kernel)) 9 := by decide +kernel

def row556 : ProjectionRecord :=
  ⟨.defect,
    [⟨(263731/500000), (12493157/10000000), (2110579/1250000)⟩,
     ⟨(371437/1000000), (7569389/10000000), (10213751/10000000)⟩],
    .empty⟩

theorem checked556 : row556.check Seed.band01.val.rho (Seed.band01.val.signs[7]'(by decide +kernel)) 10 := by decide +kernel

def row557 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2636891/5000000), (6180669/5000000), (131717/78125)⟩,
     ⟨(148319/400000), (7491579/10000000), (2038931/2000000)⟩],
    .empty⟩

theorem checked557 : row557.check Seed.band01.val.rho (Seed.band01.val.signs[7]'(by decide +kernel)) 11 := by decide +kernel

def row558 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5272091/10000000), (12231451/10000000), (16832191/10000000)⟩,
     ⟨(1850587/5000000), (7413701/10000000), (2543541/2500000)⟩],
    .empty⟩

theorem checked558 : row558.check Seed.band01.val.rho (Seed.band01.val.signs[7]'(by decide +kernel)) 12 := by decide +kernel

def row559 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5235353/10000000), (12105699/10000000), (16681351/10000000)⟩,
     ⟨(3673349/10000000), (7328523/10000000), (1006577/1000000)⟩],
    .empty⟩

theorem checked559 : row559.check Seed.band01.val.rho (Seed.band01.val.signs[7]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed039 : SignedCertificate Seed.band01.val.rho
    (Seed.band01.val.signs[7]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row546, checked546⟩
  | ⟨1, _⟩ => ⟨row547, checked547⟩
  | ⟨2, _⟩ => ⟨row548, checked548⟩
  | ⟨3, _⟩ => ⟨row549, checked549⟩
  | ⟨4, _⟩ => ⟨row550, checked550⟩
  | ⟨5, _⟩ => ⟨row551, checked551⟩
  | ⟨6, _⟩ => ⟨row552, checked552⟩
  | ⟨7, _⟩ => ⟨row553, checked553⟩
  | ⟨8, _⟩ => ⟨row554, checked554⟩
  | ⟨9, _⟩ => ⟨row555, checked555⟩
  | ⟨10, _⟩ => ⟨row556, checked556⟩
  | ⟨11, _⟩ => ⟨row557, checked557⟩
  | ⟨12, _⟩ => ⟨row558, checked558⟩
  | ⟨13, _⟩ => ⟨row559, checked559⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step15.Projection
