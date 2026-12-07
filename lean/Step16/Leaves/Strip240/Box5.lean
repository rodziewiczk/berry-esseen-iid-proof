module

public import Step16.CountPlacement.Strip240

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip240

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input33 : CountLeafInput :=
  ⟨(3/4),
   [],
   [⟨5, (2/7), (481/1680), (-9/32), (-2026530553/10000000000), (141261193/78125000), (904296875000000000000/11865940212002966485053), 2⟩],
   [⟨5, (2/7), (481/1680), (-1/4), (-423002179/2500000000), (141261193/78125000), (1109375000000000000000/11865940212002966485053), 2⟩],
   (8640625/22364057)⟩

theorem checked33 : input33.check 16 strip240Cell33 strip240Box5.domain := by decide +kernel

def input34 : CountLeafInput :=
  ⟨(3/4),
   [],
   [⟨5, (481/1680), (241/840), (-9/32), (-2044791137/10000000000), (18092668991/10000000000), (1683593750000000000000/23746628052005936657013), 2⟩],
   [⟨5, (481/1680), (241/840), (-1/4), (-427685961/2500000000), (18092668991/10000000000), (2093750000000000000000/23746628052005936657013), 2⟩],
   (38069404800000/104279057853113)⟩

theorem checked34 : input34.check 16 strip240Cell34 strip240Box5.domain := by decide +kernel

def input35 : CountLeafInput :=
  ⟨(3/4),
   [],
   [⟨5, (2/7), (241/840), (-1/4), (-902310143/5000000000), (18092668991/10000000000), (2093750000000000000000/23746628052005936657013), 2⟩],
   [⟨5, (2/7), (241/840), 0, (842469603/10000000000), (18092668991/10000000000), (125000000000000000000/552247164000138061791), 3⟩],
   (20737500/22364057)⟩

theorem checked35 : input35.check 16 strip240Cell35 strip240Box5.domain := by decide +kernel

def input36 : CountLeafInput :=
  ⟨(3/4),
   [],
   [⟨5, (2/7), (241/840), 0, (842469603/10000000000), (18092668991/10000000000), (125000000000000000000/552247164000138061791), 3⟩],
   [⟨5, (2/7), (241/840), (1/4), (1701956151/5000000000), (18092668991/10000000000), (31250000000000000000/85727899104714572769), 3⟩],
   (32834375/22364057)⟩

theorem checked36 : input36.check 16 strip240Cell36 strip240Box5.domain := by decide +kernel

def input37 : CountLeafInput :=
  ⟨(37/64),
   [1],
   [⟨6, (2/7), (241/840), (-3/4), (-5346955213/10000000000), (18092668991/10000000000), (31250000000000000000/85727899104714572769), 3⟩],
   [⟨6, (2/7), (241/840), (-1/2), (-2017269647/10000000000), (18092668991/10000000000), (11937500000000000000000/23746628052005936657013), 4⟩],
   (225144703252161/148697187500000)⟩

theorem checked37 : input37.check 16 strip240Cell37 strip240Box5.domain := by decide +kernel

def lookup5 : ℕ → Option (CertifiedRectangle strip240Box5.domain 16)
  | 33 => some ⟨strip240Cell33, input33.certify checked33⟩
  | 34 => some ⟨strip240Cell34, input34.certify checked34⟩
  | 35 => some ⟨strip240Cell35, input35.certify checked35⟩
  | 36 => some ⟨strip240Cell36, input36.certify checked36⟩
  | 37 => some ⟨strip240Cell37, input37.certify checked37⟩
  | _ => none

theorem covers5 : strip240Box5.checkLeaves lookup5 := by decide +kernel

end Sharp.Step16.Leaves.Strip240
