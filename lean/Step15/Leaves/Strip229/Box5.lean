module

public import Step15.CountPlacement.Strip229

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip229

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input17 : CountLeafInput :=
  ⟨(41/64),
   [(5/4)],
   [⟨5, (229/840), (23/84), (-3/4), (-324365317/500000000), (17270112991/10000000000), (312500000000000000000/3777837217557677998983), 2⟩],
   [⟨5, (229/840), (23/84), (-11/16), (-1430291241/2500000000), (17270112991/10000000000), (449218750000000000000/3777837217557677998983), 2⟩],
   (6545273437500/12980592472367)⟩

theorem checked17 : input17.check 15 strip229Cell17 strip229Box5.domain := by decide +kernel

def input18 : CountLeafInput :=
  ⟨(41/64),
   [(3/2)],
   [⟨5, (229/840), (23/84), (-11/16), (-1430291241/2500000000), (17270112991/10000000000), (449218750000000000000/3777837217557677998983), 2⟩],
   [⟨5, (229/840), (23/84), (-5/8), (-2479156533/5000000000), (17270112991/10000000000), (195312500000000000000/1259279072519225999661), 2⟩],
   (8377950000000/12980592472367)⟩

theorem checked18 : input18.check 15 strip229Cell18 strip229Box5.domain := by decide +kernel

def input19 : CountLeafInput :=
  ⟨(41/64),
   [1],
   [⟨5, (229/840), (23/84), (-5/8), (-2479156533/5000000000), (17270112991/10000000000), (195312500000000000000/1259279072519225999661), 2⟩],
   [⟨5, (229/840), (23/84), (-1/2), (-3446380793/10000000000), (17270112991/10000000000), (859375000000000000000/3777837217557677998983), 3⟩],
   (12043303125000/12980592472367)⟩

theorem checked19 : input19.check 15 strip229Cell19 strip229Box5.domain := by decide +kernel

def input20 : CountLeafInput :=
  ⟨(41/64),
   [(3/2)],
   [⟨5, (229/840), (23/84), (-1/2), (-3446380793/10000000000), (17270112991/10000000000), (859375000000000000000/3777837217557677998983), 3⟩],
   [⟨5, (229/840), (23/84), 0, (284047191/1250000000), (17270112991/10000000000), (1953125000000000000000/3777837217557677998983), 4⟩],
   (2127976168883364513/1298059247236700000)⟩

theorem checked20 : input20.check 15 strip229Cell20 strip229Box5.domain := by decide +kernel

def lookup5 : ℕ → Option (CertifiedRectangle strip229Box5.domain 15)
  | 17 => some ⟨strip229Cell17, input17.certify checked17⟩
  | 18 => some ⟨strip229Cell18, input18.certify checked18⟩
  | 19 => some ⟨strip229Cell19, input19.certify checked19⟩
  | 20 => some ⟨strip229Cell20, input20.certify checked20⟩
  | _ => none

theorem covers5 : strip229Box5.checkLeaves lookup5 := by decide +kernel

end Sharp.Step15.Leaves.Strip229
