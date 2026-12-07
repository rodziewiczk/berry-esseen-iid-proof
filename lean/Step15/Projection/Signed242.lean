module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row3388 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1022461/1250000), (19030881/10000000), (7780649/5000000)⟩],
    .empty⟩

theorem checked3388 : row3388.check Seed.band07.val.rho (Seed.band07.val.signs[18]'(by decide +kernel)) 0 := by decide +kernel

def row3389 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8250169/10000000), (1893673/1000000), (3985767/2500000)⟩],
    .empty⟩

theorem checked3389 : row3389.check Seed.band07.val.rho (Seed.band07.val.signs[18]'(by decide +kernel)) 1 := by decide +kernel

def row3390 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8166999/10000000), (18542517/10000000), (8124123/5000000)⟩],
    .empty⟩

theorem checked3390 : row3390.check Seed.band07.val.rho (Seed.band07.val.signs[18]'(by decide +kernel)) 2 := by decide +kernel

def row3391 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1616327/2000000), (9071763/5000000), (2064913/1250000)⟩],
    .empty⟩

theorem checked3391 : row3391.check Seed.band07.val.rho (Seed.band07.val.signs[18]'(by decide +kernel)) 3 := by decide +kernel

def row3392 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4012623/5000000), (17774617/10000000), (262163/156250)⟩],
    .empty⟩

theorem checked3392 : row3392.check Seed.band07.val.rho (Seed.band07.val.signs[18]'(by decide +kernel)) 4 := by decide +kernel

def row3393 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8028693/10000000), (3526751/2000000), (2154959/1250000)⟩],
    .empty⟩

theorem checked3393 : row3393.check Seed.band07.val.rho (Seed.band07.val.signs[18]'(by decide +kernel)) 5 := by decide +kernel

def row3394 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8012451/10000000), (17453987/10000000), (353039/200000)⟩],
    .empty⟩

theorem checked3394 : row3394.check Seed.band07.val.rho (Seed.band07.val.signs[18]'(by decide +kernel)) 6 := by decide +kernel

def row3395 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8219959/10000000), (3456829/2000000), (4515751/2500000)⟩,
     ⟨(5160647/10000000), (9530083/10000000), (10849219/10000000)⟩],
    .empty⟩

theorem checked3395 : row3395.check Seed.band07.val.rho (Seed.band07.val.signs[18]'(by decide +kernel)) 7 := by decide +kernel

def row3396 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1047781/1250000), (8532949/5000000), (18413671/10000000)⟩,
     ⟨(5281933/10000000), (933983/1000000), (1109441/1000000)⟩],
    .empty⟩

theorem checked3396 : row3396.check Seed.band07.val.rho (Seed.band07.val.signs[18]'(by decide +kernel)) 8 := by decide +kernel

def row3397 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1066807/1250000), (2103653/1250000), (18732317/10000000)⟩,
     ⟨(1074293/2000000), (9142429/10000000), (2246431/2000000)⟩],
    .empty⟩

theorem checked3397 : row3397.check Seed.band07.val.rho (Seed.band07.val.signs[18]'(by decide +kernel)) 9 := by decide +kernel

def row3398 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1742439/2000000), (16604789/10000000), (19046481/10000000)⟩,
     ⟨(2709941/5000000), (8942181/10000000), (2811623/2500000)⟩],
    .empty⟩

theorem checked3398 : row3398.check Seed.band07.val.rho (Seed.band07.val.signs[18]'(by decide +kernel)) 10 := by decide +kernel

def row3399 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1768091/2000000), (8166697/5000000), (19298773/10000000)⟩,
     ⟨(2728621/5000000), (1746443/2000000), (2807303/2500000)⟩],
    .empty⟩

theorem checked3399 : row3399.check Seed.band07.val.rho (Seed.band07.val.signs[18]'(by decide +kernel)) 11 := by decide +kernel

def row3400 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1791033/2000000), (160457/100000), (19517217/10000000)⟩,
     ⟨(5485809/10000000), (8516987/10000000), (5594133/5000000)⟩],
    .empty⟩

theorem checked3400 : row3400.check Seed.band07.val.rho (Seed.band07.val.signs[18]'(by decide +kernel)) 12 := by decide +kernel

def row3401 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(8980609/10000000), (7856041/5000000), (9794101/5000000)⟩,
     ⟨(54171/100000), (8288153/10000000), (10855697/10000000)⟩],
    .empty⟩

theorem checked3401 : row3401.check Seed.band07.val.rho (Seed.band07.val.signs[18]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed242 : SignedCertificate Seed.band07.val.rho
    (Seed.band07.val.signs[18]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row3388, checked3388⟩
  | ⟨1, _⟩ => ⟨row3389, checked3389⟩
  | ⟨2, _⟩ => ⟨row3390, checked3390⟩
  | ⟨3, _⟩ => ⟨row3391, checked3391⟩
  | ⟨4, _⟩ => ⟨row3392, checked3392⟩
  | ⟨5, _⟩ => ⟨row3393, checked3393⟩
  | ⟨6, _⟩ => ⟨row3394, checked3394⟩
  | ⟨7, _⟩ => ⟨row3395, checked3395⟩
  | ⟨8, _⟩ => ⟨row3396, checked3396⟩
  | ⟨9, _⟩ => ⟨row3397, checked3397⟩
  | ⟨10, _⟩ => ⟨row3398, checked3398⟩
  | ⟨11, _⟩ => ⟨row3399, checked3399⟩
  | ⟨12, _⟩ => ⟨row3400, checked3400⟩
  | ⟨13, _⟩ => ⟨row3401, checked3401⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step15.Projection
