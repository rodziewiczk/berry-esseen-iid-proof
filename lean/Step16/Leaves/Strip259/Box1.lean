module

public import Step16.CountPlacement.Strip259

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip259

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input4 : CountLeafInput :=
  ⟨(53/64),
   [(5/4)],
   [⟨5, (37/120), (13/42), (-1/2), (-2412936553/5000000000), (924594659/500000000), (-11875000000/48541219587), 2⟩],
   [⟨5, (37/120), (13/42), (-1/4), (-1155569747/5000000000), (924594659/500000000), (-5312500000/48541219587), 2⟩],
   (-1942291927477371513225805311006829870821/5840730780099832426765000000000000000000)⟩

theorem checked4 : input4.check 16 strip259Cell4 strip259Box1.domain := by decide +kernel

def input5 : CountLeafInput :=
  ⟨(53/64),
   [],
   [⟨5, (37/120), (13/42), (-1/4), (-1155569747/5000000000), (924594659/500000000), (-5312500000/48541219587), 2⟩],
   [⟨5, (37/120), (13/42), 0, (240944691/10000000000), (924594659/500000000), (2000000000000000000000/77665951356019416487839), 2⟩],
   (957480000000/7091016287857)⟩

theorem checked5 : input5.check 16 strip259Cell5 strip259Box1.domain := by decide +kernel

def input6 : CountLeafInput :=
  ⟨(53/64),
   [],
   [⟨5, (37/120), (13/42), 0, (240944691/10000000000), (924594659/500000000), (2000000000000000000000/77665951356019416487839), 2⟩],
   [⟨5, (37/120), (13/42), (1/8), (1516201201/10000000000), (924594659/500000000), (7250000000000000000000/77665951356019416487839), 2⟩],
   (12452278886516186901/35455081439285000000)⟩

theorem checked6 : input6.check 16 strip259Cell6 strip259Box1.domain := by decide +kernel

def input7 : CountLeafInput :=
  ⟨(53/64),
   [],
   [⟨5, (4951596497938809/16000000000000000), (13/42), (1/8), (848927081/5000000000), (924594659/500000000), (7250000000000000000000/77665951356019416487839), 2⟩],
   [⟨5, (4951596497938809/16000000000000000), (13/42), (1/4), (2965092061/10000000000), (924594659/500000000), (12500000000000000000000/77665951356019416487839), 2⟩],
   (88549538748559551296000000000000000000000/252899038540390569957471025836536206159383)⟩

theorem checked7 : input7.check 16 strip259Cell7 strip259Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip259Box1.domain 16)
  | 4 => some ⟨strip259Cell4, input4.certify checked4⟩
  | 5 => some ⟨strip259Cell5, input5.certify checked5⟩
  | 6 => some ⟨strip259Cell6, input6.certify checked6⟩
  | 7 => some ⟨strip259Cell7, input7.certify checked7⟩
  | _ => none

theorem covers1 : strip259Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step16.Leaves.Strip259
