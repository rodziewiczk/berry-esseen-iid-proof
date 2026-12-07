module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row98 : ProjectionRecord :=
  ⟨.defect,
    [⟨(65661/200000), (1545817/1250000), (1381359/1000000)⟩],
    .empty⟩

theorem checked98 : row98.check Seed.band00.val.rho (Seed.band00.val.signs[7]'(by decide +kernel)) 0 := by decide +kernel

def row99 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3285621/10000000), (1235659/1000000), (6911693/5000000)⟩],
    .empty⟩

theorem checked99 : row99.check Seed.band00.val.rho (Seed.band00.val.signs[7]'(by decide +kernel)) 1 := by decide +kernel

def row100 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3288041/10000000), (6149847/5000000), (2766451/2000000)⟩],
    .empty⟩

theorem checked100 : row100.check Seed.band00.val.rho (Seed.band00.val.signs[7]'(by decide +kernel)) 2 := by decide +kernel

def row101 : ProjectionRecord :=
  ⟨.defect,
    [⟨(822577/2500000), (12225571/10000000), (13840199/10000000)⟩],
    .empty⟩

theorem checked101 : row101.check Seed.band00.val.rho (Seed.band00.val.signs[7]'(by decide +kernel)) 3 := by decide +kernel

def row102 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1637353/5000000), (3030599/2500000), (13819561/10000000)⟩],
    .empty⟩

theorem checked102 : row102.check Seed.band00.val.rho (Seed.band00.val.signs[7]'(by decide +kernel)) 4 := by decide +kernel

def row103 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1638329/5000000), (6024131/5000000), (13825709/10000000)⟩],
    .empty⟩

theorem checked103 : row103.check Seed.band00.val.rho (Seed.band00.val.signs[7]'(by decide +kernel)) 5 := by decide +kernel

def row104 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3278449/10000000), (11974139/10000000), (691547/500000)⟩],
    .empty⟩

theorem checked104 : row104.check Seed.band00.val.rho (Seed.band00.val.signs[7]'(by decide +kernel)) 6 := by decide +kernel

def row105 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3280077/10000000), (1190003/1000000), (6917629/5000000)⟩,
     ⟨(2349011/10000000), (1708457/2500000), (8389581/10000000)⟩],
    .empty⟩

theorem checked105 : row105.check Seed.band00.val.rho (Seed.band00.val.signs[7]'(by decide +kernel)) 7 := by decide +kernel

def row106 : ProjectionRecord :=
  ⟨.defect,
    [⟨(164077/500000), (11825937/10000000), (2767733/2000000)⟩,
     ⟨(2349013/10000000), (848967/1250000), (2100973/2500000)⟩],
    .empty⟩

theorem checked106 : row106.check Seed.band00.val.rho (Seed.band00.val.signs[7]'(by decide +kernel)) 8 := by decide +kernel

def row107 : ProjectionRecord :=
  ⟨.defect,
    [⟨(656567/2000000), (2350373/2000000), (6920583/5000000)⟩,
     ⟨(7333/31250), (6749603/10000000), (8400809/10000000)⟩],
    .empty⟩

theorem checked107 : row107.check Seed.band00.val.rho (Seed.band00.val.signs[7]'(by decide +kernel)) 9 := by decide +kernel

def row108 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3283961/10000000), (11677817/10000000), (6921381/5000000)⟩,
     ⟨(586009/2500000), (838429/1250000), (1049661/1250000)⟩],
    .empty⟩

theorem checked108 : row108.check Seed.band00.val.rho (Seed.band00.val.signs[7]'(by decide +kernel)) 10 := by decide +kernel

def row109 : ProjectionRecord :=
  ⟨.defect,
    [⟨(821229/2500000), (2900949/2500000), (13843459/10000000)⟩,
     ⟨(1170719/5000000), (3332613/5000000), (4196663/5000000)⟩],
    .empty⟩

theorem checked109 : row109.check Seed.band00.val.rho (Seed.band00.val.signs[7]'(by decide +kernel)) 11 := by decide +kernel

def row110 : ProjectionRecord :=
  ⟨.defect,
    [⟨(656347/2000000), (5764903/5000000), (1727881/1250000)⟩,
     ⟨(73029/312500), (3311241/5000000), (2094111/2500000)⟩],
    .empty⟩

theorem checked110 : row110.check Seed.band00.val.rho (Seed.band00.val.signs[7]'(by decide +kernel)) 12 := by decide +kernel

def row111 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3268591/10000000), (229117/200000), (1718977/1250000)⟩,
     ⟨(465551/2000000), (3289181/5000000), (4164089/5000000)⟩],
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

end Sharp.Seventeen.Projection
