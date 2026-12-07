module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row4704 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9626371/10000000), (20384451/10000000), (19464479/10000000)⟩],
    .empty⟩

theorem checked4704 : row4704.check Seed.band10.val.rho (Seed.band10.val.signs[16]'(by decide +kernel)) 0 := by decide +kernel

def row4705 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1926713/2000000), (1256829/625000), (2489539/1250000)⟩],
    .empty⟩

theorem checked4705 : row4705.check Seed.band10.val.rho (Seed.band10.val.signs[16]'(by decide +kernel)) 1 := by decide +kernel

def row4706 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9778713/10000000), (9813751/5000000), (20324707/10000000)⟩],
    .empty⟩

theorem checked4706 : row4706.check Seed.band10.val.rho (Seed.band10.val.signs[16]'(by decide +kernel)) 2 := by decide +kernel

def row4707 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10041229/10000000), (4776527/2500000), (5159443/2500000)⟩],
    .empty⟩

theorem checked4707 : row4707.check Seed.band10.val.rho (Seed.band10.val.signs[16]'(by decide +kernel)) 3 := by decide +kernel

def row4708 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10277917/10000000), (18569091/10000000), (10440083/5000000)⟩],
    .empty⟩

theorem checked4708 : row4708.check Seed.band10.val.rho (Seed.band10.val.signs[16]'(by decide +kernel)) 4 := by decide +kernel

def row4709 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5248647/5000000), (18026837/10000000), (21062529/10000000)⟩],
    .empty⟩

theorem checked4709 : row4709.check Seed.band10.val.rho (Seed.band10.val.signs[16]'(by decide +kernel)) 5 := by decide +kernel

def row4710 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5342191/5000000), (17480103/10000000), (21179229/10000000)⟩],
    .empty⟩

theorem checked4710 : row4710.check Seed.band10.val.rho (Seed.band10.val.signs[16]'(by decide +kernel)) 6 := by decide +kernel

def row4711 : ProjectionRecord :=
  ⟨.defect,
    [⟨(34137/31250), (2136549/1250000), (21451511/10000000)⟩],
    .empty⟩

theorem checked4711 : row4711.check Seed.band10.val.rho (Seed.band10.val.signs[16]'(by decide +kernel)) 7 := by decide +kernel

def row4712 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1117469/1000000), (1050581/625000), (4371947/2000000)⟩],
    .empty⟩

theorem checked4712 : row4712.check Seed.band10.val.rho (Seed.band10.val.signs[16]'(by decide +kernel)) 8 := by decide +kernel

def row4713 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5699173/5000000), (8248411/5000000), (22212889/10000000)⟩,
     ⟨(1575751/2500000), (1793163/2000000), (6367863/5000000)⟩],
    .empty⟩

theorem checked4713 : row4713.check Seed.band10.val.rho (Seed.band10.val.signs[16]'(by decide +kernel)) 9 := by decide +kernel

def row4714 : ProjectionRecord :=
  ⟨.defect,
    [⟨(72453/62500), (16156417/10000000), (11255059/5000000)⟩,
     ⟨(6339053/10000000), (8686949/10000000), (3170497/2500000)⟩],
    .empty⟩

theorem checked4714 : row4714.check Seed.band10.val.rho (Seed.band10.val.signs[16]'(by decide +kernel)) 10 := by decide +kernel

def row4715 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1463999/1250000), (246213/156250), (22723583/10000000)⟩,
     ⟨(3174833/5000000), (4197181/5000000), (2514443/2000000)⟩],
    .empty⟩

theorem checked4715 : row4715.check Seed.band10.val.rho (Seed.band10.val.signs[16]'(by decide +kernel)) 11 := by decide +kernel

def row4716 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5920911/5000000), (7684787/5000000), (22907387/10000000)⟩,
     ⟨(3170089/5000000), (4047941/5000000), (12424447/10000000)⟩],
    .empty⟩

theorem checked4716 : row4716.check Seed.band10.val.rho (Seed.band10.val.signs[16]'(by decide +kernel)) 12 := by decide +kernel

def row4717 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11799221/10000000), (2986609/2000000), (571297/250000)⟩,
     ⟨(6234959/10000000), (7777913/10000000), (12046307/10000000)⟩],
    .empty⟩

theorem checked4717 : row4717.check Seed.band10.val.rho (Seed.band10.val.signs[16]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed336 : SignedCertificate Seed.band10.val.rho
    (Seed.band10.val.signs[16]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row4704, checked4704⟩
  | ⟨1, _⟩ => ⟨row4705, checked4705⟩
  | ⟨2, _⟩ => ⟨row4706, checked4706⟩
  | ⟨3, _⟩ => ⟨row4707, checked4707⟩
  | ⟨4, _⟩ => ⟨row4708, checked4708⟩
  | ⟨5, _⟩ => ⟨row4709, checked4709⟩
  | ⟨6, _⟩ => ⟨row4710, checked4710⟩
  | ⟨7, _⟩ => ⟨row4711, checked4711⟩
  | ⟨8, _⟩ => ⟨row4712, checked4712⟩
  | ⟨9, _⟩ => ⟨row4713, checked4713⟩
  | ⟨10, _⟩ => ⟨row4714, checked4714⟩
  | ⟨11, _⟩ => ⟨row4715, checked4715⟩
  | ⟨12, _⟩ => ⟨row4716, checked4716⟩
  | ⟨13, _⟩ => ⟨row4717, checked4717⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step15.Projection
