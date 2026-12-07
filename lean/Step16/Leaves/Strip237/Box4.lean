module

public import Step16.CountPlacement.Strip237

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip237

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input16 : CountLeafInput :=
  ⟨(61/64),
   [],
   [⟨4, (79/280), (17/60), (1/8), (1477250233/10000000000), (18024674447/10000000000), (-437500000/1931215119), 2⟩],
   [⟨4, (79/280), (17/60), (3/16), (1051927849/5000000000), (18024674447/10000000000), (-2593750000/13518505833), 2⟩],
   (-850844922330472300698170711866397817777/1329504594771440496535000000000000000000)⟩

theorem checked16 : input16.check 16 strip237Cell16 strip237Box4.domain := by decide +kernel

def input17 : CountLeafInput :=
  ⟨(47/64),
   [(5/4)],
   [⟨5, (79/280), (95/336), (-13/16), (-7660314271/10000000000), (9006603461/5000000000), (-1765625000/9456933633), 2⟩],
   [⟨5, (79/280), (95/336), (-3/4), (-6990578071/10000000000), (9006603461/5000000000), (-1437500000/9456933633), 2⟩],
   (-1727221043741796875/3317773125831904442)⟩

theorem checked17 : input17.check 16 strip237Cell17 strip237Box4.domain := by decide +kernel

def input18 : CountLeafInput :=
  ⟨(47/64),
   [(5/4)],
   [⟨5, (95/336), (17/60), (-13/16), (-1533498997/2000000000), (18024674447/10000000000), (-2593750000/13518505833), 2⟩],
   [⟨5, (95/336), (17/60), (-3/4), (-174993103/250000000), (18024674447/10000000000), (-2125000000/13518505833), 2⟩],
   (-123722493342885000000/230032176061153449221)⟩

theorem checked18 : input18.check 16 strip237Cell18 strip237Box4.domain := by decide +kernel

def input19 : CountLeafInput :=
  ⟨(47/64),
   [1],
   [⟨5, (79/280), (17/60), (-3/4), (-7100931847/10000000000), (18024674447/10000000000), (-2125000000/13518505833), 2⟩],
   [⟨5, (79/280), (17/60), (-1/2), (-2198749653/5000000000), (18024674447/10000000000), (-250000000/13518505833), 2⟩],
   (-7507565423000000000/265900918954288099307)⟩

theorem checked19 : input19.check 16 strip237Cell19 strip237Box4.domain := by decide +kernel

def input20 : CountLeafInput :=
  ⟨(47/64),
   [(7/4)],
   [⟨5, (79/280), (17/60), (-1/2), (-2198749653/5000000000), (18024674447/10000000000), (-250000000/13518505833), 2⟩],
   [⟨5, (79/280), (17/60), 0, (48787799/500000000), (18024674447/10000000000), (3500000000000000000000/13518505836003379626459), 3⟩],
   (35543866919473129/102793801698750000)⟩

theorem checked20 : input20.check 16 strip237Cell20 strip237Box4.domain := by decide +kernel

def lookup4 : ℕ → Option (CertifiedRectangle strip237Box4.domain 16)
  | 16 => some ⟨strip237Cell16, input16.certify checked16⟩
  | 17 => some ⟨strip237Cell17, input17.certify checked17⟩
  | 18 => some ⟨strip237Cell18, input18.certify checked18⟩
  | 19 => some ⟨strip237Cell19, input19.certify checked19⟩
  | 20 => some ⟨strip237Cell20, input20.certify checked20⟩
  | _ => none

theorem covers4 : strip237Box4.checkLeaves lookup4 := by decide +kernel

end Sharp.Step16.Leaves.Strip237
