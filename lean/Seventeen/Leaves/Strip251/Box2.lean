module

public import Seventeen.CountPlacement.Strip251

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip251

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input7 : CountLeafInput :=
  ⟨(55/64),
   [],
   [⟨5, (251/840), (3/10), 0, (3460343/200000000), (4723610907/2500000000), (-500000000000000000000/9447221811873563976599), 2⟩],
   [⟨5, (251/840), (3/10), (1/2), (5212257201/10000000000), (4723610907/2500000000), (400000000000000000000/1889444362787481615451), 3⟩],
   (591483270000000/676712561730239)⟩

theorem checked7 : input7.check 17 strip251Cell7 strip251Box2.domain := by decide +kernel

def input8 : CountLeafInput :=
  ⟨(11/16),
   [1],
   [⟨6, (251/840), (3/10), (-1/2), (-971105831/2500000000), (4723610907/2500000000), (400000000000000000000/1889444362787481615451), 3⟩],
   [⟨6, (251/840), (3/10), 0, (42476169/250000000), (4723610907/2500000000), (900000000000000000000/1889444362787481615451), 4⟩],
   (412294578549454806849/338356280865119500000)⟩

theorem checked8 : input8.check 17 strip251Cell8 strip251Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip251Box2.domain 17)
  | 7 => some ⟨strip251Cell7, input7.certify checked7⟩
  | 8 => some ⟨strip251Cell8, input8.certify checked8⟩
  | _ => none

theorem covers2 : strip251Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip251
