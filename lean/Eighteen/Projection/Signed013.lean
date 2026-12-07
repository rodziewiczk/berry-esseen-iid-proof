module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row182 : ProjectionRecord :=
  ⟨.defect,
    [⟨(227207/1000000), (11980077/10000000), (10688909/10000000)⟩],
    .empty⟩

theorem checked182 : row182.check Seed.band00.val.rho (Seed.band00.val.signs[13]'(by decide +kernel)) 0 := by decide +kernel

def row183 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2267681/10000000), (11953077/10000000), (10713773/10000000)⟩],
    .empty⟩

theorem checked183 : row183.check Seed.band00.val.rho (Seed.band00.val.signs[13]'(by decide +kernel)) 1 := by decide +kernel

def row184 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2252031/10000000), (11858257/10000000), (5368663/5000000)⟩],
    .empty⟩

theorem checked184 : row184.check Seed.band00.val.rho (Seed.band00.val.signs[13]'(by decide +kernel)) 2 := by decide +kernel

def row185 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1118203/5000000), (1470421/1250000), (672473/625000)⟩],
    .empty⟩

theorem checked185 : row185.check Seed.band00.val.rho (Seed.band00.val.signs[13]'(by decide +kernel)) 3 := by decide +kernel

def row186 : ProjectionRecord :=
  ⟨.defect,
    [⟨(277601/1250000), (5834207/5000000), (5390249/5000000)⟩],
    .empty⟩

theorem checked186 : row186.check Seed.band00.val.rho (Seed.band00.val.signs[13]'(by decide +kernel)) 4 := by decide +kernel

def row187 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1102621/5000000), (5786701/5000000), (2700029/2500000)⟩,
     ⟨(689681/5000000), (9273/15625), (6383859/10000000)⟩],
    .empty⟩

theorem checked187 : row187.check Seed.band00.val.rho (Seed.band00.val.signs[13]'(by decide +kernel)) 5 := by decide +kernel

def row188 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2189711/10000000), (5739169/5000000), (10818423/10000000)⟩,
     ⟨(344559/2500000), (5880783/10000000), (200077/312500)⟩],
    .empty⟩

theorem checked188 : row188.check Seed.band00.val.rho (Seed.band00.val.signs[13]'(by decide +kernel)) 6 := by decide +kernel

def row189 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2174217/10000000), (11383229/10000000), (541771/500000)⟩,
     ⟨(1377123/10000000), (5823957/10000000), (3210341/5000000)⟩],
    .empty⟩

theorem checked189 : row189.check Seed.band00.val.rho (Seed.band00.val.signs[13]'(by decide +kernel)) 7 := by decide +kernel

def row190 : ProjectionRecord :=
  ⟨.defect,
    [⟨(539691/2500000), (11288079/10000000), (2712777/2500000)⟩,
     ⟨(1376017/10000000), (1441787/2500000), (643851/1000000)⟩],
    .empty⟩

theorem checked190 : row190.check Seed.band00.val.rho (Seed.band00.val.signs[13]'(by decide +kernel)) 8 := by decide +kernel

def row191 : ProjectionRecord :=
  ⟨.defect,
    [⟨(428671/2000000), (174889/156250), (10865489/10000000)⟩,
     ⟨(1373091/10000000), (142759/250000), (6438793/10000000)⟩],
    .empty⟩

theorem checked191 : row191.check Seed.band00.val.rho (Seed.band00.val.signs[13]'(by decide +kernel)) 9 := by decide +kernel

def row192 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1063997/5000000), (2219537/2000000), (2719641/2500000)⟩,
     ⟨(684727/5000000), (5653601/10000000), (3216241/5000000)⟩],
    .empty⟩

theorem checked192 : row192.check Seed.band00.val.rho (Seed.band00.val.signs[13]'(by decide +kernel)) 10 := by decide +kernel

def row193 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2112683/10000000), (5501227/5000000), (2178067/2000000)⟩,
     ⟨(1365733/10000000), (1399219/2500000), (3212773/5000000)⟩],
    .empty⟩

theorem checked193 : row193.check Seed.band00.val.rho (Seed.band00.val.signs[13]'(by decide +kernel)) 11 := by decide +kernel

def row194 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1053313/5000000), (1363401/1250000), (5450403/5000000)⟩,
     ⟨(1362073/10000000), (5540913/10000000), (1604851/2500000)⟩],
    .empty⟩

theorem checked194 : row194.check Seed.band00.val.rho (Seed.band00.val.signs[13]'(by decide +kernel)) 12 := by decide +kernel

def row195 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2098169/10000000), (5405977/5000000), (10850779/10000000)⟩,
     ⟨(1354049/10000000), (5485033/10000000), (6374609/10000000)⟩],
    .empty⟩

theorem checked195 : row195.check Seed.band00.val.rho (Seed.band00.val.signs[13]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed013 : SignedCertificate Seed.band00.val.rho
    (Seed.band00.val.signs[13]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row182, checked182⟩
  | ⟨1, _⟩ => ⟨row183, checked183⟩
  | ⟨2, _⟩ => ⟨row184, checked184⟩
  | ⟨3, _⟩ => ⟨row185, checked185⟩
  | ⟨4, _⟩ => ⟨row186, checked186⟩
  | ⟨5, _⟩ => ⟨row187, checked187⟩
  | ⟨6, _⟩ => ⟨row188, checked188⟩
  | ⟨7, _⟩ => ⟨row189, checked189⟩
  | ⟨8, _⟩ => ⟨row190, checked190⟩
  | ⟨9, _⟩ => ⟨row191, checked191⟩
  | ⟨10, _⟩ => ⟨row192, checked192⟩
  | ⟨11, _⟩ => ⟨row193, checked193⟩
  | ⟨12, _⟩ => ⟨row194, checked194⟩
  | ⟨13, _⟩ => ⟨row195, checked195⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Eighteen.Projection
