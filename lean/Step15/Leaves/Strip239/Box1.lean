module

public import Step15.CountPlacement.Strip239

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip239

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input5 : CountLeafInput :=
  ⟨(57/64),
   [1],
   [⟨4, (239/840), (22276500232729/78125000000000), (-3/4), (-3372935079/5000000000), (3497154597/2000000000), (-1027088044683968000000/1748577298074595590419), 3⟩],
   [⟨4, (239/840), (22276500232729/78125000000000), (-1/2), (-4526124529/10000000000), (3497154597/2000000000), (-777088044683968000000/1748577298074595590419), 3⟩],
   (-529384805122749124129972657999267490625000/386684513661174745622909715841529362954489)⟩

theorem checked5 : input5.check 15 strip239Cell5 strip239Box1.domain := by decide +kernel

def input6 : CountLeafInput :=
  ⟨(57/64),
   [],
   [⟨4, (239/840), (2/7), (-1/2), (-461352861/1000000000), (8748177653/5000000000), (-27500000000000000000000/61237243562439225831893), 3⟩],
   [⟨4, (239/840), (2/7), 0, (214324137/10000000000), (8748177653/5000000000), (-10000000000000000000000/61237243562439225831893), 2⟩],
   (-277510236809409503086327058580288722363770937967/433827012790444330179687500000000000000000000000)⟩

theorem checked6 : input6.check 15 strip239Cell6 strip239Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip239Box1.domain 15)
  | 5 => some ⟨strip239Cell5, input5.certify checked5⟩
  | 6 => some ⟨strip239Cell6, input6.certify checked6⟩
  | _ => none

theorem covers1 : strip239Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step15.Leaves.Strip239
