module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row98 : ProjectionRecord :=
  ⟨.defect,
    [⟨(711773/2000000), (6237423/5000000), (6959189/5000000)⟩],
    .empty⟩

theorem checked98 : row98.check Seed.band00.val.rho (Seed.band00.val.signs[7]'(by decide +kernel)) 0 := by decide +kernel

def row99 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1780797/5000000), (12464751/10000000), (3481991/2500000)⟩],
    .empty⟩

theorem checked99 : row99.check Seed.band00.val.rho (Seed.band00.val.signs[7]'(by decide +kernel)) 1 := by decide +kernel

def row100 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1782081/5000000), (12407811/10000000), (871039/625000)⟩,
     ⟨(2530947/10000000), (3540803/5000000), (2092439/2500000)⟩],
    .empty⟩

theorem checked100 : row100.check Seed.band00.val.rho (Seed.band00.val.signs[7]'(by decide +kernel)) 2 := by decide +kernel

def row101 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3566567/10000000), (12333683/10000000), (6972181/5000000)⟩,
     ⟨(2535073/10000000), (7048197/10000000), (4207039/5000000)⟩],
    .empty⟩

theorem checked101 : row101.check Seed.band00.val.rho (Seed.band00.val.signs[7]'(by decide +kernel)) 3 := by decide +kernel

def row102 : ProjectionRecord :=
  ⟨.defect,
    [⟨(354867/1000000), (12228811/10000000), (6960941/5000000)⟩,
     ⟨(1268039/5000000), (3506321/5000000), (4217747/5000000)⟩],
    .empty⟩

theorem checked102 : row102.check Seed.band00.val.rho (Seed.band00.val.signs[7]'(by decide +kernel)) 4 := by decide +kernel

def row103 : ProjectionRecord :=
  ⟨.defect,
    [⟨(177537/500000), (759667/625000), (13927831/10000000)⟩,
     ⟨(2536491/10000000), (279159/400000), (8452837/10000000)⟩],
    .empty⟩

theorem checked103 : row103.check Seed.band00.val.rho (Seed.band00.val.signs[7]'(by decide +kernel)) 5 := by decide +kernel

def row104 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3552639/10000000), (12080543/10000000), (6966433/5000000)⟩,
     ⟨(2536897/10000000), (6945177/10000000), (264683/312500)⟩],
    .empty⟩

theorem checked104 : row104.check Seed.band00.val.rho (Seed.band00.val.signs[7]'(by decide +kernel)) 6 := by decide +kernel

def row105 : ProjectionRecord :=
  ⟨.defect,
    [⟨(888591/2500000), (12006427/10000000), (13936989/10000000)⟩,
     ⟨(1268647/5000000), (3453891/5000000), (8486549/10000000)⟩],
    .empty⟩

theorem checked105 : row105.check Seed.band00.val.rho (Seed.band00.val.signs[7]'(by decide +kernel)) 7 := by decide +kernel

def row106 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3555913/10000000), (11932329/10000000), (2788041/2000000)⟩,
     ⟨(1268689/5000000), (107273/156250), (1062617/1250000)⟩],
    .empty⟩

theorem checked106 : row106.check Seed.band00.val.rho (Seed.band00.val.signs[7]'(by decide +kernel)) 8 := by decide +kernel

def row107 : ProjectionRecord :=
  ⟨.defect,
    [⟨(889321/2500000), (11858251/10000000), (3485629/2500000)⟩,
     ⟨(2534831/10000000), (3411559/5000000), (8498039/10000000)⟩],
    .empty⟩

theorem checked107 : row107.check Seed.band00.val.rho (Seed.band00.val.signs[7]'(by decide +kernel)) 9 := by decide +kernel

def row108 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1779237/5000000), (2946049/2500000), (6971963/5000000)⟩,
     ⟨(2532207/10000000), (3390361/5000000), (84947/100000)⟩],
    .empty⟩

theorem checked108 : row108.check Seed.band00.val.rho (Seed.band00.val.signs[7]'(by decide +kernel)) 10 := by decide +kernel

def row109 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3559483/10000000), (1463771/1250000), (13944439/10000000)⟩,
     ⟨(1264751/5000000), (6738287/10000000), (1698183/2000000)⟩],
    .empty⟩

theorem checked109 : row109.check Seed.band00.val.rho (Seed.band00.val.signs[7]'(by decide +kernel)) 11 := by decide +kernel

def row110 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1778043/5000000), (1163617/1000000), (139239/100000)⟩,
     ⟨(252471/1000000), (669527/1000000), (338963/400000)⟩],
    .empty⟩

theorem checked110 : row110.check Seed.band00.val.rho (Seed.band00.val.signs[7]'(by decide +kernel)) 12 := by decide +kernel

def row111 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3542077/10000000), (5781103/5000000), (554107/400000)⟩,
     ⟨(502339/2000000), (831119/1250000), (4205863/5000000)⟩],
    .empty⟩

theorem checked111 : row111.check Seed.band00.val.rho (Seed.band00.val.signs[7]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed007 : SignedCertificate Seed.band00.val.rho
    (Seed.band00.val.signs[7]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row98, checked98⟩
  | ⟨1, _⟩ => ⟨row99, checked99⟩
  | ⟨2, _⟩ => ⟨row100, checked100⟩
  | ⟨3, _⟩ => ⟨row101, checked101⟩
  | ⟨4, _⟩ => ⟨row102, checked102⟩
  | ⟨5, _⟩ => ⟨row103, checked103⟩
  | ⟨6, _⟩ => ⟨row104, checked104⟩
  | ⟨7, _⟩ => ⟨row105, checked105⟩
  | ⟨8, _⟩ => ⟨row106, checked106⟩
  | ⟨9, _⟩ => ⟨row107, checked107⟩
  | ⟨10, _⟩ => ⟨row108, checked108⟩
  | ⟨11, _⟩ => ⟨row109, checked109⟩
  | ⟨12, _⟩ => ⟨row110, checked110⟩
  | ⟨13, _⟩ => ⟨row111, checked111⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step16.Projection
