module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row98 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1946361/5000000), (2524657/2000000), (14058179/10000000)⟩,
     ⟨(1374071/5000000), (7208341/10000000), (525449/625000)⟩],
    .empty⟩

theorem checked98 : row98.check Seed.band00.val.rho (Seed.band00.val.signs[7]'(by decide +kernel)) 0 := by decide +kernel

def row99 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1947731/5000000), (12611839/10000000), (7033351/5000000)⟩,
     ⟨(110113/400000), (1802053/2500000), (338193/400000)⟩],
    .empty⟩

theorem checked99 : row99.check Seed.band00.val.rho (Seed.band00.val.signs[7]'(by decide +kernel)) 1 := by decide +kernel

def row100 : ProjectionRecord :=
  ⟨.defect,
    [⟨(389803/1000000), (6276807/5000000), (2814863/2000000)⟩,
     ⟨(2757637/10000000), (7183137/10000000), (13603/16000)⟩],
    .empty⟩

theorem checked100 : row100.check Seed.band00.val.rho (Seed.band00.val.signs[7]'(by decide +kernel)) 2 := by decide +kernel

def row101 : ProjectionRecord :=
  ⟨.defect,
    [⟨(487553/1250000), (12478337/10000000), (7040511/5000000)⟩,
     ⟨(2762569/10000000), (3574429/5000000), (8548333/10000000)⟩],
    .empty⟩

theorem checked101 : row101.check Seed.band00.val.rho (Seed.band00.val.signs[7]'(by decide +kernel)) 3 := by decide +kernel

def row102 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3902641/10000000), (12403091/10000000), (1760853/1250000)⟩,
     ⟨(1382211/5000000), (1778613/2500000), (8574231/10000000)⟩],
    .empty⟩

theorem checked102 : row102.check Seed.band00.val.rho (Seed.band00.val.signs[7]'(by decide +kernel)) 4 := by decide +kernel

def row103 : ProjectionRecord :=
  ⟨.defect,
    [⟨(970371/2500000), (192111/156250), (14060531/10000000)⟩,
     ⟨(345547/1250000), (7077577/10000000), (2146879/2500000)⟩],
    .empty⟩

theorem checked103 : row103.check Seed.band00.val.rho (Seed.band00.val.signs[7]'(by decide +kernel)) 5 := by decide +kernel

def row104 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1941669/5000000), (2443981/2000000), (1758073/1250000)⟩,
     ⟨(552993/2000000), (7042939/10000000), (1075607/1250000)⟩],
    .empty⟩

theorem checked104 : row104.check Seed.band00.val.rho (Seed.band00.val.signs[7]'(by decide +kernel)) 6 := by decide +kernel

def row105 : ProjectionRecord :=
  ⟨.defect,
    [⟨(242813/625000), (2428949/2000000), (14067741/10000000)⟩,
     ⟨(2765543/10000000), (7004583/10000000), (4310931/5000000)⟩],
    .empty⟩

theorem checked105 : row105.check Seed.band00.val.rho (Seed.band00.val.signs[7]'(by decide +kernel)) 7 := by decide +kernel

def row106 : ProjectionRecord :=
  ⟨.defect,
    [⟨(388649/1000000), (12069627/10000000), (2814001/2000000)⟩,
     ⟨(1382877/5000000), (6961431/10000000), (431821/500000)⟩],
    .empty⟩

theorem checked106 : row106.check Seed.band00.val.rho (Seed.band00.val.signs[7]'(by decide +kernel)) 8 := by decide +kernel

def row107 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1943891/5000000), (2998639/2500000), (7035691/5000000)⟩,
     ⟨(2762903/10000000), (6918243/10000000), (8632533/10000000)⟩],
    .empty⟩

theorem checked107 : row107.check Seed.band00.val.rho (Seed.band00.val.signs[7]'(by decide +kernel)) 9 := by decide +kernel

def row108 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3888883/10000000), (2979883/2500000), (14071873/10000000)⟩,
     ⟨(1379981/5000000), (429689/625000), (862819/1000000)⟩],
    .empty⟩

theorem checked108 : row108.check Seed.band00.val.rho (Seed.band00.val.signs[7]'(by decide +kernel)) 10 := by decide +kernel

def row109 : ProjectionRecord :=
  ⟨.defect,
    [⟨(388979/1000000), (148057/125000), (7035741/5000000)⟩,
     ⟨(275693/1000000), (213493/312500), (8623387/10000000)⟩],
    .empty⟩

theorem checked109 : row109.check Seed.band00.val.rho (Seed.band00.val.signs[7]'(by decide +kernel)) 11 := by decide +kernel

def row110 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3886407/10000000), (11769643/10000000), (14051999/10000000)⟩,
     ⟨(68717/250000), (271457/400000), (107419/125000)⟩],
    .empty⟩

theorem checked110 : row110.check Seed.band00.val.rho (Seed.band00.val.signs[7]'(by decide +kernel)) 12 := by decide +kernel

def row111 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3871037/10000000), (182731/156250), (13979179/10000000)⟩,
     ⟨(2732803/10000000), (6738167/10000000), (133183/156250)⟩],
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

end Sharp.Step15.Projection
