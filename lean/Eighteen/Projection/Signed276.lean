module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row3864 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1964009/2500000), (1235423/625000), (7401451/5000000)⟩],
    .empty⟩

theorem checked3864 : row3864.check Seed.band08.val.rho (Seed.band08.val.signs[20]'(by decide +kernel)) 0 := by decide +kernel

def row3865 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7925777/10000000), (19760017/10000000), (3035613/2000000)⟩],
    .empty⟩

theorem checked3865 : row3865.check Seed.band08.val.rho (Seed.band08.val.signs[20]'(by decide +kernel)) 1 := by decide +kernel

def row3866 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7934443/10000000), (19514941/10000000), (15633297/10000000)⟩],
    .empty⟩

theorem checked3866 : row3866.check Seed.band08.val.rho (Seed.band08.val.signs[20]'(by decide +kernel)) 2 := by decide +kernel

def row3867 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1594383/2000000), (19456987/10000000), (16230749/10000000)⟩],
    .empty⟩

theorem checked3867 : row3867.check Seed.band08.val.rho (Seed.band08.val.signs[20]'(by decide +kernel)) 3 := by decide +kernel

def row3868 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1595393/2000000), (19355697/10000000), (16780453/10000000)⟩],
    .empty⟩

theorem checked3868 : row3868.check Seed.band08.val.rho (Seed.band08.val.signs[20]'(by decide +kernel)) 4 := by decide +kernel

def row3869 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7972041/10000000), (4807651/2500000), (8650627/5000000)⟩],
    .empty⟩

theorem checked3869 : row3869.check Seed.band08.val.rho (Seed.band08.val.signs[20]'(by decide +kernel)) 5 := by decide +kernel

def row3870 : ProjectionRecord :=
  ⟨.defect,
    [⟨(998299/1250000), (9553549/5000000), (17817061/10000000)⟩],
    .empty⟩

theorem checked3870 : row3870.check Seed.band08.val.rho (Seed.band08.val.signs[20]'(by decide +kernel)) 6 := by decide +kernel

def row3871 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1593223/2000000), (18938371/10000000), (18277197/10000000)⟩,
     ⟨(2703639/5000000), (2659357/2500000), (11447733/10000000)⟩],
    .empty⟩

theorem checked3871 : row3871.check Seed.band08.val.rho (Seed.band08.val.signs[20]'(by decide +kernel)) 7 := by decide +kernel

def row3872 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7912783/10000000), (9362833/5000000), (4670509/2500000)⟩,
     ⟨(5504579/10000000), (5203127/5000000), (5821163/5000000)⟩],
    .empty⟩

theorem checked3872 : row3872.check Seed.band08.val.rho (Seed.band08.val.signs[20]'(by decide +kernel)) 8 := by decide +kernel

def row3873 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4013769/5000000), (18516529/10000000), (19077701/10000000)⟩,
     ⟨(5613481/10000000), (637649/625000), (2375553/2000000)⟩],
    .empty⟩

theorem checked3873 : row3873.check Seed.band08.val.rho (Seed.band08.val.signs[20]'(by decide +kernel)) 9 := by decide +kernel

def row3874 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8190759/10000000), (18285961/10000000), (19437223/10000000)⟩,
     ⟨(5666849/10000000), (999687/1000000), (11921323/10000000)⟩],
    .empty⟩

theorem checked3874 : row3874.check Seed.band08.val.rho (Seed.band08.val.signs[20]'(by decide +kernel)) 10 := by decide +kernel

def row3875 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8317009/10000000), (3602549/2000000), (19738747/10000000)⟩,
     ⟨(2846057/5000000), (244541/250000), (11872687/10000000)⟩],
    .empty⟩

theorem checked3875 : row3875.check Seed.band08.val.rho (Seed.band08.val.signs[20]'(by decide +kernel)) 11 := by decide +kernel

def row3876 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8431537/10000000), (4430173/2500000), (1250269/625000)⟩,
     ⟨(2854313/5000000), (9560277/10000000), (184333/156250)⟩,
     ⟨(688083/1250000), (9124557/10000000), (2731161/2500000)⟩],
    .empty⟩

theorem checked3876 : row3876.check Seed.band08.val.rho (Seed.band08.val.signs[20]'(by decide +kernel)) 12 := by decide +kernel

def row3877 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(427533/500000), (4359001/2500000), (202277/100000)⟩,
     ⟨(2825711/5000000), (2333661/2500000), (11470681/10000000)⟩],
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

end Sharp.Eighteen.Projection
