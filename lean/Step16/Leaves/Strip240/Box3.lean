module

public import Step16.CountPlacement.Strip240

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip240

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input21 : CountLeafInput :=
  ⟨(3/4),
   [(5/4)],
   [⟨5, (2/7), (241/840), (-13/16), (-3903162583/5000000000), (18092668991/10000000000), (-21156250000/94986512187), 2⟩],
   [⟨5, (2/7), (241/840), (-3/4), (-7149323577/10000000000), (18092668991/10000000000), (-17875000000/94986512187), 2⟩],
   (-55374422629718366701507813044792465459/89347013901636290375000000000000000000)⟩

theorem checked21 : input21.check 16 strip240Cell21 strip240Box3.domain := by decide +kernel

def input22 : CountLeafInput :=
  ⟨(3/4),
   [(5/4)],
   [⟨5, (2/7), (241/840), (-3/4), (-7149323577/10000000000), (18092668991/10000000000), (-17875000000/94986512187), 2⟩],
   [⟨5, (2/7), (241/840), (-1/2), (-4486189997/10000000000), (18092668991/10000000000), (-4750000000/94986512187), 2⟩],
   (-98748334111875000/714776111213090323)⟩

theorem checked22 : input22.check 16 strip240Cell22 strip240Box3.domain := by decide +kernel

def input23 : CountLeafInput :=
  ⟨(3/4),
   [(7/4)],
   [⟨5, (2/7), (241/840), (-1/2), (-4486189997/10000000000), (18092668991/10000000000), (-4750000000/94986512187), 2⟩],
   [⟨5, (2/7), (241/840), 0, (842469603/10000000000), (18092668991/10000000000), (125000000000000000000/552247164000138061791), 3⟩],
   (157588232270455707/447281140000000000)⟩

theorem checked23 : input23.check 16 strip240Cell23 strip240Box3.domain := by decide +kernel

def lookup3 : ℕ → Option (CertifiedRectangle strip240Box3.domain 16)
  | 21 => some ⟨strip240Cell21, input21.certify checked21⟩
  | 22 => some ⟨strip240Cell22, input22.certify checked22⟩
  | 23 => some ⟨strip240Cell23, input23.certify checked23⟩
  | _ => none

theorem covers3 : strip240Box3.checkLeaves lookup3 := by decide +kernel

end Sharp.Step16.Leaves.Strip240
