module

public import Step16.CountPlacement.Strip237

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip237

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input3 : CountLeafInput :=
  ⟨(61/64),
   [],
   [⟨4, (79/280), (17/60), (-1/2), (-2212148473/5000000000), (18024674447/10000000000), (-7750000000/13518505833), 3⟩],
   [⟨4, (79/280), (17/60), 0, (239449191/10000000000), (18024674447/10000000000), (-4000000000/13518505833), 2⟩],
   (-144317898284636164549877514176467293/155090418835806281269531250000000000)⟩

theorem checked3 : input3.check 16 strip237Cell3 strip237Box1.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(61/64),
   [],
   [⟨4, (79/280), (17/60), 0, (239449191/10000000000), (18024674447/10000000000), (-4000000000/13518505833), 2⟩],
   [⟨4, (79/280), (17/60), (1/8), (1477250233/10000000000), (18024674447/10000000000), (-437500000/1931215119), 2⟩],
   (-396111541996000000000/532022172774349867267)⟩

theorem checked4 : input4.check 16 strip237Cell4 strip237Box1.domain := by decide +kernel

def input5 : CountLeafInput :=
  ⟨(61/64),
   [],
   [⟨4, (79/280), (95/336), (1/8), (1579314789/10000000000), (9006603461/5000000000), (-2093750000/9456933633), 2⟩],
   [⟨4, (79/280), (95/336), (3/16), (441397427/2000000000), (9006603461/5000000000), (-1765625000/9456933633), 2⟩],
   (-101824290622348782353061/144115034633017949800000)⟩

theorem checked5 : input5.check 16 strip237Cell5 strip237Box1.domain := by decide +kernel

def input6 : CountLeafInput :=
  ⟨(61/64),
   [],
   [⟨4, (95/336), (17/60), (1/8), (789561911/5000000000), (18024674447/10000000000), (-437500000/1931215119), 2⟩],
   [⟨4, (95/336), (17/60), (3/16), (1103342621/5000000000), (18024674447/10000000000), (-2593750000/13518505833), 2⟩],
   (-15236046199288829340708579/21628522785926546856250000)⟩

theorem checked6 : input6.check 16 strip237Cell6 strip237Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip237Box1.domain 16)
  | 3 => some ⟨strip237Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip237Cell4, input4.certify checked4⟩
  | 5 => some ⟨strip237Cell5, input5.certify checked5⟩
  | 6 => some ⟨strip237Cell6, input6.certify checked6⟩
  | _ => none

theorem covers1 : strip237Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step16.Leaves.Strip237
