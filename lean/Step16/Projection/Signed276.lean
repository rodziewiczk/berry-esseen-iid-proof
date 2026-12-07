module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row3864 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9140469/10000000), (19992047/10000000), (15041389/10000000)⟩],
    .empty⟩

theorem checked3864 : row3864.check Seed.band08.val.rho (Seed.band08.val.signs[20]'(by decide +kernel)) 0 := by decide +kernel

def row3865 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9224177/10000000), (19985909/10000000), (15416543/10000000)⟩],
    .empty⟩

theorem checked3865 : row3865.check Seed.band08.val.rho (Seed.band08.val.signs[20]'(by decide +kernel)) 1 := by decide +kernel

def row3866 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1848633/2000000), (3949251/2000000), (3176629/2000000)⟩],
    .empty⟩

theorem checked3866 : row3866.check Seed.band08.val.rho (Seed.band08.val.signs[20]'(by decide +kernel)) 2 := by decide +kernel

def row3867 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9293923/10000000), (984721/500000), (8242017/5000000)⟩],
    .empty⟩

theorem checked3867 : row3867.check Seed.band08.val.rho (Seed.band08.val.signs[20]'(by decide +kernel)) 3 := by decide +kernel

def row3868 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2326289/2500000), (3919481/2000000), (2129383/1250000)⟩,
     ⟨(6048933/10000000), (11508203/10000000), (2655987/2500000)⟩],
    .empty⟩

theorem checked3868 : row3868.check Seed.band08.val.rho (Seed.band08.val.signs[20]'(by decide +kernel)) 4 := by decide +kernel

def row3869 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9304129/10000000), (19475951/10000000), (8778201/5000000)⟩,
     ⟨(6043049/10000000), (11306117/10000000), (11063767/10000000)⟩],
    .empty⟩

theorem checked3869 : row3869.check Seed.band08.val.rho (Seed.band08.val.signs[20]'(by decide +kernel)) 5 := by decide +kernel

def row3870 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4664963/5000000), (9679837/5000000), (361527/200000)⟩,
     ⟨(1530631/2500000), (5549389/5000000), (11486909/10000000)⟩],
    .empty⟩

theorem checked3870 : row3870.check Seed.band08.val.rho (Seed.band08.val.signs[20]'(by decide +kernel)) 6 := by decide +kernel

def row3871 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9311543/10000000), (4798691/2500000), (3707413/2000000)⟩,
     ⟨(6285359/10000000), (10877061/10000000), (5928361/5000000)⟩],
    .empty⟩

theorem checked3871 : row3871.check Seed.band08.val.rho (Seed.band08.val.signs[20]'(by decide +kernel)) 7 := by decide +kernel

def row3872 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4625837/5000000), (4745789/2500000), (3787951/2000000)⟩,
     ⟨(6404183/10000000), (2128619/2000000), (12059031/10000000)⟩],
    .empty⟩

theorem checked3872 : row3872.check Seed.band08.val.rho (Seed.band08.val.signs[20]'(by decide +kernel)) 8 := by decide +kernel

def row3873 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2344989/2500000), (18778771/10000000), (19336963/10000000)⟩,
     ⟨(3270613/5000000), (2610277/2500000), (12315227/10000000)⟩],
    .empty⟩

theorem checked3873 : row3873.check Seed.band08.val.rho (Seed.band08.val.signs[20]'(by decide +kernel)) 9 := by decide +kernel

def row3874 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9568413/10000000), (9276099/5000000), (1969731/1000000)⟩,
     ⟨(6616871/10000000), (10238141/10000000), (6195419/5000000)⟩,
     ⟨(6359029/10000000), (4883029/5000000), (5735709/5000000)⟩],
    .empty⟩

theorem checked3874 : row3874.check Seed.band08.val.rho (Seed.band08.val.signs[20]'(by decide +kernel)) 10 := by decide +kernel

def row3875 : ProjectionRecord :=
  ⟨.live,
    [⟨(4855461/5000000), (18280179/10000000), (3999399/2000000)⟩,
     ⟨(6660299/10000000), (2506049/2500000), (1547009/1250000)⟩,
     ⟨(3186269/5000000), (1192107/1250000), (11369477/10000000)⟩,
     ⟨(6351299/10000000), (9490983/10000000), (11285721/10000000)⟩,
     ⟨(1587439/2500000), (4743737/5000000), (11279489/10000000)⟩,
     ⟨(1587411/2500000), (9487217/10000000), (5639517/5000000)⟩,
     ⟨(1587409/2500000), (4743599/5000000), (11279001/10000000)⟩,
     ⟨(1269927/2000000), (9487197/10000000), (5639499/5000000)⟩],
    .live ⟨⟨(4599423604473621799/10776653660234375000), (6177230055760753201/13770319352812500000)⟩, ⟨(137941166851/159065817536), (44065021929/39766454384)⟩, ⟨(1269927/2000000), (9487197/10000000), (5639499/5000000)⟩⟩⟩

theorem checked3875 : row3875.check Seed.band08.val.rho (Seed.band08.val.signs[20]'(by decide +kernel)) 11 := by decide +kernel

def row3876 : ProjectionRecord :=
  ⟨.live,
    [⟨(9840173/10000000), (8994667/5000000), (10130427/5000000)⟩,
     ⟨(3327923/5000000), (392151/400000), (12228919/10000000)⟩,
     ⟨(3186247/5000000), (4648663/5000000), (2245261/2000000)⟩,
     ⟨(1270137/2000000), (1850569/2000000), (5570333/5000000)⟩,
     ⟨(6349037/10000000), (9249327/10000000), (11134057/10000000)⟩,
     ⟨(6348913/10000000), (9249059/10000000), (2783389/2500000)⟩,
     ⟨(6348903/10000000), (9249039/10000000), (5566759/5000000)⟩,
     ⟨(3174451/5000000), (9249037/10000000), (2226703/2000000)⟩],
    .live ⟨⟨(4504217828223621799/10681447883984375000), (6177230055760753201/13674795944062500000)⟩, ⟨(136722532915/159065817536), (43759347021/39766454384)⟩, ⟨(3174451/5000000), (9249037/10000000), (2226703/2000000)⟩⟩⟩

theorem checked3876 : row3876.check Seed.band08.val.rho (Seed.band08.val.signs[20]'(by decide +kernel)) 12 := by decide +kernel

def row3877 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(998001/1000000), (1770961/1000000), (409729/200000)⟩,
     ⟨(653851/1000000), (9563827/10000000), (11797451/10000000)⟩],
    .empty⟩

theorem checked3877 : row3877.check Seed.band08.val.rho (Seed.band08.val.signs[20]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed276 : SignedCertificate Seed.band08.val.rho
    (Seed.band08.val.signs[20]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row3864, checked3864⟩
  | ⟨1, _⟩ => ⟨row3865, checked3865⟩
  | ⟨2, _⟩ => ⟨row3866, checked3866⟩
  | ⟨3, _⟩ => ⟨row3867, checked3867⟩
  | ⟨4, _⟩ => ⟨row3868, checked3868⟩
  | ⟨5, _⟩ => ⟨row3869, checked3869⟩
  | ⟨6, _⟩ => ⟨row3870, checked3870⟩
  | ⟨7, _⟩ => ⟨row3871, checked3871⟩
  | ⟨8, _⟩ => ⟨row3872, checked3872⟩
  | ⟨9, _⟩ => ⟨row3873, checked3873⟩
  | ⟨10, _⟩ => ⟨row3874, checked3874⟩
  | ⟨11, _⟩ => ⟨row3875, checked3875⟩
  | ⟨12, _⟩ => ⟨row3876, checked3876⟩
  | ⟨13, _⟩ => ⟨row3877, checked3877⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step16.Projection
