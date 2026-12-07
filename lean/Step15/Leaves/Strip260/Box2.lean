module

public import Step15.CountPlacement.Strip260

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip260

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input16 : CountLeafInput :=
  ⟨1,
   [],
   [⟨4, (13/42), (87/280), (-1/2), (-882197379/2000000000), (17923626239/10000000000), (-16250000000000000000000/25093076733768328280471), 4⟩],
   [⟨4, (13/42), (87/280), 0, (184332713/10000000000), (17923626239/10000000000), (-9250000000000000000000/25093076733768328280471), 3⟩],
   (-1107237375027210584786319664223145399/1020810511292373314500000000000000000)⟩

theorem checked16 : input16.check 15 strip260Cell16 strip260Box2.domain := by decide +kernel

def input17 : CountLeafInput :=
  ⟨1,
   [],
   [⟨4, (13/42), (87/280), 0, (184332713/10000000000), (17923626239/10000000000), (-9250000000000000000000/25093076733768328280471), 3⟩],
   [⟨4, (13/42), (87/280), (1/4), (2679849361/10000000000), (17923626239/10000000000), (-5750000000000000000000/25093076733768328280471), 2⟩],
   (-40471225662656250000/59207009654957652241)⟩

theorem checked17 : input17.check 15 strip260Cell17 strip260Box2.domain := by decide +kernel

def input18 : CountLeafInput :=
  ⟨1,
   [0],
   [⟨4, (13/42), (87/280), (1/4), (2679849361/10000000000), (17923626239/10000000000), (-5750000000000000000000/25093076733768328280471), 2⟩],
   [⟨4, (13/42), (87/280), (1/2), (1314070383/2500000000), (17923626239/10000000000), (-2250000000000000000000/25093076733768328280471), 2⟩],
   (-1238421568255288426013949/1894624308958644871712000)⟩

theorem checked18 : input18.check 15 strip260Cell18 strip260Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip260Box2.domain 15)
  | 16 => some ⟨strip260Cell16, input16.certify checked16⟩
  | 17 => some ⟨strip260Cell17, input17.certify checked17⟩
  | 18 => some ⟨strip260Cell18, input18.certify checked18⟩
  | _ => none

theorem covers2 : strip260Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Step15.Leaves.Strip260
