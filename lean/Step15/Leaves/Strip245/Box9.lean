module

public import Step15.CountPlacement.Strip245

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip245

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input51 : CountLeafInput :=
  ⟨(59/64),
   [],
   [⟨4, (7/24), (491/1680), (1/8), (379054017/2500000000), (3522881353/2000000000), (-1812500000000000000000/12330084734745304531123), 2⟩],
   [⟨4, (7/24), (491/1680), (3/16), (1073570273/5000000000), (3522881353/2000000000), (-1375000000000000000000/12330084734745304531123), 2⟩],
   (-471265615074804646069024956392859/1318247954392813969039916992187500)⟩

theorem checked51 : input51.check 15 strip245Cell51 strip245Box9.domain := by decide +kernel

def input52 : CountLeafInput :=
  ⟨(59/64),
   [],
   [⟨4, (491/1680), (41/140), (1/8), (756601379/5000000000), (3524983717/2000000000), (-625000000000000000000/4112481002686265506003), 2⟩],
   [⟨4, (491/1680), (41/140), (3/16), (83751/390625), (3524983717/2000000000), (-1437500000000000000000/12337443008058796518009), 2⟩],
   (-84773109353622956016521275498583667/226730485156342352771972656250000000)⟩

theorem checked52 : input52.check 15 strip245Cell52 strip245Box9.domain := by decide +kernel

def input53 : CountLeafInput :=
  ⟨(45/64),
   [(5/4)],
   [⟨5, (7/24), (41/140), (-13/16), (-3868915639/5000000000), (3524983717/2000000000), (-1437500000000000000000/12337443008058796518009), 2⟩],
   [⟨5, (7/24), (41/140), (-3/4), (-7039349147/10000000000), (3524983717/2000000000), (-1000000000000000000000/12337443008058796518009), 2⟩],
   (-45124828037109375/189301249225923674)⟩

theorem checked53 : input53.check 15 strip245Cell53 strip245Box9.domain := by decide +kernel

def input54 : CountLeafInput :=
  ⟨(45/64),
   [(5/4)],
   [⟨5, (7/24), (41/140), (-3/4), (-7039349147/10000000000), (3524983717/2000000000), (-1000000000000000000000/12337443008058796518009), 2⟩],
   [⟨5, (7/24), (41/140), (-1/2), (-4234105279/10000000000), (3524983717/2000000000), (78125000000000000000/1285150313622194830671), 2⟩],
   (-1865509916944885649499/10817214241481352800000)⟩

theorem checked54 : input54.check 15 strip245Cell54 strip245Box9.domain := by decide +kernel

def lookup9 : ℕ → Option (CertifiedRectangle strip245Box9.domain 15)
  | 51 => some ⟨strip245Cell51, input51.certify checked51⟩
  | 52 => some ⟨strip245Cell52, input52.certify checked52⟩
  | 53 => some ⟨strip245Cell53, input53.certify checked53⟩
  | 54 => some ⟨strip245Cell54, input54.certify checked54⟩
  | _ => none

theorem covers9 : strip245Box9.checkLeaves lookup9 := by decide +kernel

end Sharp.Step15.Leaves.Strip245
