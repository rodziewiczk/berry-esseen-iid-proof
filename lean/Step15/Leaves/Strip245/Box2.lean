module

public import Step15.CountPlacement.Strip245

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip245

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input5 : CountLeafInput :=
  ⟨(59/64),
   [1],
   [⟨4, (7/24), (41/140), (-1/2), (-2293066569/5000000000), (3524983717/2000000000), (-6250000000000000000000/12337443008058796518009), 3⟩],
   [⟨4, (7/24), (41/140), (-3/8), (-344564871/1000000000), (3524983717/2000000000), (-5375000000000000000000/12337443008058796518009), 3⟩],
   (-49160915525240649370869937389131841/38332436092808529500000000000000000)⟩

theorem checked5 : input5.check 15 strip245Cell5 strip245Box2.domain := by decide +kernel

def input6 : CountLeafInput :=
  ⟨(59/64),
   [],
   [⟨4, (7/24), (41/140), (-3/8), (-344564871/1000000000), (3524983717/2000000000), (-5375000000000000000000/12337443008058796518009), 3⟩],
   [⟨4, (7/24), (41/140), (-1/4), (-56734757/250000000), (3524983717/2000000000), (-1500000000000000000000/4112481002686265506003), 3⟩],
   (-9866845884375000000/9123119790088430021)⟩

theorem checked6 : input6.check 15 strip245Cell6 strip245Box2.domain := by decide +kernel

def input7 : CountLeafInput :=
  ⟨(59/64),
   [],
   [⟨4, (7/24), (41/140), (-1/4), (-56734757/250000000), (3524983717/2000000000), (-1500000000000000000000/4112481002686265506003), 3⟩],
   [⟨4, (7/24), (41/140), 0, (169781373/10000000000), (3524983717/2000000000), (-2750000000000000000000/12337443008058796518009), 2⟩],
   (-6106250441250000000/9123119790088430021)⟩

theorem checked7 : input7.check 15 strip245Cell7 strip245Box2.domain := by decide +kernel

def input8 : CountLeafInput :=
  ⟨(59/64),
   [],
   [⟨4, (7/24), (41/140), 0, (169781373/10000000000), (3524983717/2000000000), (-2750000000000000000000/12337443008058796518009), 2⟩],
   [⟨4, (7/24), (41/140), (1/16), (396188637/5000000000), (3524983717/2000000000), (-2312500000000000000000/12337443008058796518009), 2⟩],
   (-10873620470452277840193/16291285339443625037500)⟩

theorem checked8 : input8.check 15 strip245Cell8 strip245Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip245Box2.domain 15)
  | 5 => some ⟨strip245Cell5, input5.certify checked5⟩
  | 6 => some ⟨strip245Cell6, input6.certify checked6⟩
  | 7 => some ⟨strip245Cell7, input7.certify checked7⟩
  | 8 => some ⟨strip245Cell8, input8.certify checked8⟩
  | _ => none

theorem covers2 : strip245Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Step15.Leaves.Strip245
