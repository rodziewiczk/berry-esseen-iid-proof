module

public import Step15.CountPlacement.Strip245

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip245

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input47 : CountLeafInput :=
  ⟨(59/64),
   [],
   [⟨4, (7/24), (491/1680), (1/8), (379054017/2500000000), (3522881353/2000000000), (-1812500000000000000000/12330084734745304531123), 2⟩],
   [⟨4, (7/24), (491/1680), (3/16), (1073570273/5000000000), (3522881353/2000000000), (-1375000000000000000000/12330084734745304531123), 2⟩],
   (-38781987896058099009318857135113893/106765943587988140380859375000000000)⟩

theorem checked47 : input47.check 15 strip245Cell47 strip245Box8.domain := by decide +kernel

def input48 : CountLeafInput :=
  ⟨(59/64),
   [],
   [⟨4, (491/1680), (41/140), (1/8), (756601379/5000000000), (3524983717/2000000000), (-625000000000000000000/4112481002686265506003), 2⟩],
   [⟨4, (491/1680), (41/140), (3/16), (83751/390625), (3524983717/2000000000), (-1437500000000000000000/12337443008058796518009), 2⟩],
   (-16277929486255947324615005330087190921/42847952921097249493720703125000000000)⟩

theorem checked48 : input48.check 15 strip245Cell48 strip245Box8.domain := by decide +kernel

def input49 : CountLeafInput :=
  ⟨(45/64),
   [(5/4)],
   [⟨5, (7/24), (41/140), (-13/16), (-3868915639/5000000000), (3524983717/2000000000), (-1437500000000000000000/12337443008058796518009), 2⟩],
   [⟨5, (7/24), (41/140), (-3/4), (-7039349147/10000000000), (3524983717/2000000000), (-1000000000000000000000/12337443008058796518009), 2⟩],
   (-216599174578125000/894362640421313917)⟩

theorem checked49 : input49.check 15 strip245Cell49 strip245Box8.domain := by decide +kernel

def input50 : CountLeafInput :=
  ⟨(45/64),
   [1],
   [⟨5, (7/24), (41/140), (-3/4), (-7039349147/10000000000), (3524983717/2000000000), (-1000000000000000000000/12337443008058796518009), 2⟩],
   [⟨5, (7/24), (41/140), (-1/2), (-4234105279/10000000000), (3524983717/2000000000), (78125000000000000000/1285150313622194830671), 2⟩],
   (-5596529750834656948497/31941522872189782750000)⟩

theorem checked50 : input50.check 15 strip245Cell50 strip245Box8.domain := by decide +kernel

def lookup8 : ℕ → Option (CertifiedRectangle strip245Box8.domain 15)
  | 47 => some ⟨strip245Cell47, input47.certify checked47⟩
  | 48 => some ⟨strip245Cell48, input48.certify checked48⟩
  | 49 => some ⟨strip245Cell49, input49.certify checked49⟩
  | 50 => some ⟨strip245Cell50, input50.certify checked50⟩
  | _ => none

theorem covers8 : strip245Box8.checkLeaves lookup8 := by decide +kernel

end Sharp.Step15.Leaves.Strip245
