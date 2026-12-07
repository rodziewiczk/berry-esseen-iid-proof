module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row4746 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11353331/10000000), (21333583/10000000), (17220503/10000000)⟩],
    .empty⟩

theorem checked4746 : row4746.check Seed.band10.val.rho (Seed.band10.val.signs[19]'(by decide +kernel)) 0 := by decide +kernel

def row4747 : ProjectionRecord :=
  ⟨.defect,
    [⟨(720121/625000), (21297181/10000000), (3553691/2000000)⟩],
    .empty⟩

theorem checked4747 : row4747.check Seed.band10.val.rho (Seed.band10.val.signs[19]'(by decide +kernel)) 1 := by decide +kernel

def row4748 : ProjectionRecord :=
  ⟨.defect,
    [⟨(143281/125000), (20856627/10000000), (911679/500000)⟩],
    .empty⟩

theorem checked4748 : row4748.check Seed.band10.val.rho (Seed.band10.val.signs[19]'(by decide +kernel)) 2 := by decide +kernel

def row4749 : ProjectionRecord :=
  ⟨.defect,
    [⟨(570173/500000), (20418251/10000000), (4662037/2500000)⟩],
    .empty⟩

theorem checked4749 : row4749.check Seed.band10.val.rho (Seed.band10.val.signs[19]'(by decide +kernel)) 3 := by decide +kernel

def row4750 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2849313/2500000), (10084441/5000000), (2399591/1250000)⟩],
    .empty⟩

theorem checked4750 : row4750.check Seed.band10.val.rho (Seed.band10.val.signs[19]'(by decide +kernel)) 4 := by decide +kernel

def row4751 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2860679/2500000), (5013937/2500000), (9930513/5000000)⟩,
     ⟨(3638639/5000000), (11753589/10000000), (12228111/10000000)⟩],
    .empty⟩

theorem checked4751 : row4751.check Seed.band10.val.rho (Seed.band10.val.signs[19]'(by decide +kernel)) 5 := by decide +kernel

def row4752 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5801633/5000000), (19885623/10000000), (20455151/10000000)⟩,
     ⟨(7563899/10000000), (576449/500000), (2564957/2000000)⟩],
    .empty⟩

theorem checked4752 : row4752.check Seed.band10.val.rho (Seed.band10.val.signs[19]'(by decide +kernel)) 6 := by decide +kernel

def row4753 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1490921/1250000), (19682117/10000000), (21000531/10000000)⟩,
     ⟨(7851347/10000000), (11312401/10000000), (13368433/10000000)⟩],
    .empty⟩

theorem checked4753 : row4753.check Seed.band10.val.rho (Seed.band10.val.signs[19]'(by decide +kernel)) 7 := by decide +kernel

def row4754 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1223611/1000000), (1215631/625000), (2149943/1000000)⟩,
     ⟨(8082547/10000000), (5541433/5000000), (343599/250000)⟩],
    .empty⟩

theorem checked4754 : row4754.check Seed.band10.val.rho (Seed.band10.val.signs[19]'(by decide +kernel)) 8 := by decide +kernel

def row4755 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6266503/5000000), (3838979/2000000), (4390903/2000000)⟩,
     ⟨(8316551/10000000), (2710787/2500000), (282171/200000)⟩],
    .empty⟩

theorem checked4755 : row4755.check Seed.band10.val.rho (Seed.band10.val.signs[19]'(by decide +kernel)) 9 := by decide +kernel

def row4756 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1594671/1250000), (18879969/10000000), (446589/200000)⟩,
     ⟨(4195173/5000000), (2646301/2500000), (14116633/10000000)⟩],
    .empty⟩

theorem checked4756 : row4756.check Seed.band10.val.rho (Seed.band10.val.signs[19]'(by decide +kernel)) 10 := by decide +kernel

def row4757 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6500823/5000000), (4642037/2500000), (4536219/2000000)⟩,
     ⟨(1691097/2000000), (10321783/10000000), (1410799/1000000)⟩,
     ⟨(3926029/5000000), (9640481/10000000), (12495821/10000000)⟩],
    .empty⟩

theorem checked4757 : row4757.check Seed.band10.val.rho (Seed.band10.val.signs[19]'(by decide +kernel)) 11 := by decide +kernel

def row4758 : ProjectionRecord :=
  ⟨.live,
    [⟨(13175239/10000000), (18202919/10000000), (286941/125000)⟩,
     ⟨(8387353/10000000), (2008879/2000000), (13813489/10000000)⟩,
     ⟨(7810649/10000000), (9332131/10000000), (765329/625000)⟩,
     ⟨(7753601/10000000), (9248303/10000000), (754347/625000)⟩,
     ⟨(7748147/10000000), (2309949/2500000), (12052283/10000000)⟩,
     ⟨(3873813/5000000), (369559/400000), (12050627/10000000)⟩,
     ⟨(968447/1250000), (577431/625000), (3012617/2500000)⟩,
     ⟨(1936893/2500000), (9238889/10000000), (12050453/10000000)⟩],
    .live ⟨⟨(76574036590431118919/175794098130000000000), (99220061539568881081/216397811097500000000)⟩, ⟨(17579409813/19921853482), (86559124439/79687413928)⟩, ⟨(1936893/2500000), (9238889/10000000), (12050453/10000000)⟩⟩⟩

theorem checked4758 : row4758.check Seed.band10.val.rho (Seed.band10.val.signs[19]'(by decide +kernel)) 12 := by decide +kernel

def row4759 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(2662587/2000000), (890723/500000), (23164613/10000000)⟩,
     ⟨(4082037/5000000), (2432167/2500000), (828299/625000)⟩],
    .empty⟩

theorem checked4759 : row4759.check Seed.band10.val.rho (Seed.band10.val.signs[19]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed339 : SignedCertificate Seed.band10.val.rho
    (Seed.band10.val.signs[19]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row4746, checked4746⟩
  | ⟨1, _⟩ => ⟨row4747, checked4747⟩
  | ⟨2, _⟩ => ⟨row4748, checked4748⟩
  | ⟨3, _⟩ => ⟨row4749, checked4749⟩
  | ⟨4, _⟩ => ⟨row4750, checked4750⟩
  | ⟨5, _⟩ => ⟨row4751, checked4751⟩
  | ⟨6, _⟩ => ⟨row4752, checked4752⟩
  | ⟨7, _⟩ => ⟨row4753, checked4753⟩
  | ⟨8, _⟩ => ⟨row4754, checked4754⟩
  | ⟨9, _⟩ => ⟨row4755, checked4755⟩
  | ⟨10, _⟩ => ⟨row4756, checked4756⟩
  | ⟨11, _⟩ => ⟨row4757, checked4757⟩
  | ⟨12, _⟩ => ⟨row4758, checked4758⟩
  | ⟨13, _⟩ => ⟨row4759, checked4759⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step15.Projection
