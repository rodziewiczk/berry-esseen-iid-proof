module

public import Seventeen.CountPlacement.Strip253

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip253

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input2 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨5, (253/840), (127/420), (-1/2), (-2402958887/5000000000), (4734246313/2500000000), (-67250000000000000000000/198838345128753294014589), 2⟩],
   [⟨5, (253/840), (127/420), 0, (141499857/10000000000), (4734246313/2500000000), (-14750000000000000000000/198838345128753294014589), 2⟩],
   (-8196636047012827016366280061521989695053/36279207753755112053761562500000000000000)⟩

theorem checked2 : input2.check 17 strip253Cell2 strip253Box1.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨5, (253/840), (127/420), 0, (141499857/10000000000), (4734246313/2500000000), (-14750000000000000000000/198838345128753294014589), 2⟩],
   [⟨5, (253/840), (127/420), (1/8), (56249459/400000000), (4734246313/2500000000), (-1625000000000000000000/198838345128753294014589), 2⟩],
   (6702360000000/681331781476181)⟩

theorem checked3 : input3.check 17 strip253Cell3 strip253Box1.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨5, (253/840), (127/420), (1/8), (56249459/400000000), (4734246313/2500000000), (-1625000000000000000000/198838345128753294014589), 2⟩],
   [⟨5, (253/840), (127/420), (3/16), (1019602567/5000000000), (4734246313/2500000000), (987500000000000000000/39767669034418825693179), 2⟩],
   (94670835000000/681331781476181)⟩

theorem checked4 : input4.check 17 strip253Cell4 strip253Box1.domain := by decide +kernel

def input5 : CountLeafInput :=
  ⟨(11/16),
   [(5/4)],
   [⟨6, (253/840), (127/420), (-13/16), (-7634360843/10000000000), (4734246313/2500000000), (987500000000000000000/39767669034418825693179), 2⟩],
   [⟨6, (253/840), (127/420), (-3/4), (-6900668659/10000000000), (4734246313/2500000000), (2300000000000000000000/39767669034418825693179), 2⟩],
   (182639310000000/681331781476181)⟩

theorem checked5 : input5.check 17 strip253Cell5 strip253Box1.domain := by decide +kernel

def input6 : CountLeafInput :=
  ⟨(11/16),
   [1],
   [⟨6, (253/840), (127/420), (-3/4), (-6900668659/10000000000), (4734246313/2500000000), (2300000000000000000000/39767669034418825693179), 2⟩],
   [⟨6, (253/840), (127/420), (-1/2), (-1993890869/5000000000), (4734246313/2500000000), (7550000000000000000000/39767669034418825693179), 3⟩],
   (586304369948523878757/1703329453690452500000)⟩

theorem checked6 : input6.check 17 strip253Cell6 strip253Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip253Box1.domain 17)
  | 2 => some ⟨strip253Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip253Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip253Cell4, input4.certify checked4⟩
  | 5 => some ⟨strip253Cell5, input5.certify checked5⟩
  | 6 => some ⟨strip253Cell6, input6.certify checked6⟩
  | _ => none

theorem covers1 : strip253Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip253
