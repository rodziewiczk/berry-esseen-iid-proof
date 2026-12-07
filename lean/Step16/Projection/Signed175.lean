module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2450 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5155509/10000000), (8150377/5000000), (7691551/5000000)⟩],
    .empty⟩

theorem checked2450 : row2450.check Seed.band05.val.rho (Seed.band05.val.signs[15]'(by decide +kernel)) 0 := by decide +kernel

def row2451 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5182031/10000000), (8157347/5000000), (15570537/10000000)⟩],
    .empty⟩

theorem checked2451 : row2451.check Seed.band05.val.rho (Seed.band05.val.signs[15]'(by decide +kernel)) 1 := by decide +kernel

def row2452 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5118941/10000000), (1995177/1250000), (3151819/2000000)⟩],
    .empty⟩

theorem checked2452 : row2452.check Seed.band05.val.rho (Seed.band05.val.signs[15]'(by decide +kernel)) 2 := by decide +kernel

def row2453 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5098247/10000000), (3893893/2500000), (3972741/2500000)⟩],
    .empty⟩

theorem checked2453 : row2453.check Seed.band05.val.rho (Seed.band05.val.signs[15]'(by decide +kernel)) 3 := by decide +kernel

def row2454 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1287057/2500000), (7593109/5000000), (15995759/10000000)⟩],
    .empty⟩

theorem checked2454 : row2454.check Seed.band05.val.rho (Seed.band05.val.signs[15]'(by decide +kernel)) 4 := by decide +kernel

def row2455 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5217821/10000000), (3705723/2500000), (8050949/5000000)⟩],
    .empty⟩

theorem checked2455 : row2455.check Seed.band05.val.rho (Seed.band05.val.signs[15]'(by decide +kernel)) 5 := by decide +kernel

def row2456 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2627177/5000000), (14427933/10000000), (16153633/10000000)⟩],
    .empty⟩

theorem checked2456 : row2456.check Seed.band05.val.rho (Seed.band05.val.signs[15]'(by decide +kernel)) 6 := by decide +kernel

def row2457 : ProjectionRecord :=
  ⟨.defect,
    [⟨(660431/1250000), (2806881/2000000), (16179911/10000000)⟩],
    .empty⟩

theorem checked2457 : row2457.check Seed.band05.val.rho (Seed.band05.val.signs[15]'(by decide +kernel)) 7 := by decide +kernel

def row2458 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2678131/5000000), (2748191/2000000), (8144819/5000000)⟩],
    .empty⟩

theorem checked2458 : row2458.check Seed.band05.val.rho (Seed.band05.val.signs[15]'(by decide +kernel)) 8 := by decide +kernel

def row2459 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1083767/2000000), (21106/15625), (16479199/10000000)⟩],
    .empty⟩

theorem checked2459 : row2459.check Seed.band05.val.rho (Seed.band05.val.signs[15]'(by decide +kernel)) 9 := by decide +kernel

def row2460 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5500191/10000000), (1329293/1000000), (4167941/2500000)⟩],
    .empty⟩

theorem checked2460 : row2460.check Seed.band05.val.rho (Seed.band05.val.signs[15]'(by decide +kernel)) 10 := by decide +kernel

def row2461 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5573837/10000000), (6533711/5000000), (16839997/10000000)⟩],
    .empty⟩

theorem checked2461 : row2461.check Seed.band05.val.rho (Seed.band05.val.signs[15]'(by decide +kernel)) 11 := by decide +kernel

def row2462 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(1403399/2500000), (1281141/1000000), (4239397/2500000)⟩],
    .empty⟩

theorem checked2462 : row2462.check Seed.band05.val.rho (Seed.band05.val.signs[15]'(by decide +kernel)) 12 := by decide +kernel

def row2463 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(553671/1000000), (12575679/10000000), (16689239/10000000)⟩],
    .empty⟩

theorem checked2463 : row2463.check Seed.band05.val.rho (Seed.band05.val.signs[15]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed175 : SignedCertificate Seed.band05.val.rho
    (Seed.band05.val.signs[15]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row2450, checked2450⟩
  | ⟨1, _⟩ => ⟨row2451, checked2451⟩
  | ⟨2, _⟩ => ⟨row2452, checked2452⟩
  | ⟨3, _⟩ => ⟨row2453, checked2453⟩
  | ⟨4, _⟩ => ⟨row2454, checked2454⟩
  | ⟨5, _⟩ => ⟨row2455, checked2455⟩
  | ⟨6, _⟩ => ⟨row2456, checked2456⟩
  | ⟨7, _⟩ => ⟨row2457, checked2457⟩
  | ⟨8, _⟩ => ⟨row2458, checked2458⟩
  | ⟨9, _⟩ => ⟨row2459, checked2459⟩
  | ⟨10, _⟩ => ⟨row2460, checked2460⟩
  | ⟨11, _⟩ => ⟨row2461, checked2461⟩
  | ⟨12, _⟩ => ⟨row2462, checked2462⟩
  | ⟨13, _⟩ => ⟨row2463, checked2463⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step16.Projection
