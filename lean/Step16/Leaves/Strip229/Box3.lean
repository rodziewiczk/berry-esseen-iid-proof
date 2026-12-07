module

public import Step16.CountPlacement.Strip229

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip229

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input21 : CountLeafInput :=
  ⟨(45/64),
   [(3/2)],
   [⟨5, (229/840), (23/84), (-1/2), (-513008271/1250000000), (17836496001/10000000000), (25000000000000000000000/374566416084093641604021), 2⟩],
   [⟨5, (229/840), (23/84), (-1/4), (-131356759/1000000000), (17836496001/10000000000), (77500000000000000000000/374566416084093641604021), 3⟩],
   (11380048750000/12980592472367)⟩

theorem checked21 : input21.check 16 strip229Cell21 strip229Box3.domain := by decide +kernel

def input22 : CountLeafInput :=
  ⟨(45/64),
   [],
   [⟨5, (229/840), (23/84), (-1/4), (-131356759/1000000000), (17836496001/10000000000), (77500000000000000000000/374566416084093641604021), 3⟩],
   [⟨5, (229/840), (23/84), 0, (696020257/5000000000), (17836496001/10000000000), (130000000000000000000000/374566416084093641604021), 3⟩],
   (18710755000000/12980592472367)⟩

theorem checked22 : input22.check 16 strip229Cell22 strip229Box3.domain := by decide +kernel

def input23 : CountLeafInput :=
  ⟨(45/64),
   [],
   [⟨5, (229/840), (23/84), 0, (696020257/5000000000), (17836496001/10000000000), (130000000000000000000000/374566416084093641604021), 3⟩],
   [⟨5, (229/840), (23/84), (1/2), (6367765519/10000000000), (17836496001/10000000000), (235000000000000000000000/374566416084093641604021), 4⟩],
   (201916524615942485601/129805924723670000000)⟩

theorem checked23 : input23.check 16 strip229Cell23 strip229Box3.domain := by decide +kernel

def lookup3 : ℕ → Option (CertifiedRectangle strip229Box3.domain 16)
  | 21 => some ⟨strip229Cell21, input21.certify checked21⟩
  | 22 => some ⟨strip229Cell22, input22.certify checked22⟩
  | 23 => some ⟨strip229Cell23, input23.certify checked23⟩
  | _ => none

theorem covers3 : strip229Box3.checkLeaves lookup3 := by decide +kernel

end Sharp.Step16.Leaves.Strip229
