module

public import Step16.CountPlacement.Strip228

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip228

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input5 : CountLeafInput :=
  ⟨(29/32),
   [],
   [⟨4, (19/70), (229/840), (-1/2), (-4503935127/10000000000), (8906130529/5000000000), (-2828125000/5844648159), 3⟩],
   [⟨4, (19/70), (229/840), 0, (269021641/10000000000), (8906130529/5000000000), (-62500000/307613061), 2⟩],
   (-2648730457405817547840836667588917979/3744439292677964225312500000000000000)⟩

theorem checked5 : input5.check 16 strip228Cell5 strip228Box1.domain := by decide +kernel

def input6 : CountLeafInput :=
  ⟨(29/32),
   [],
   [⟨4, (19/70), (229/840), 0, (269021641/10000000000), (8906130529/5000000000), (-62500000/307613061), 2⟩],
   [⟨4, (19/70), (229/840), (1/4), (694620791/2500000000), (8906130529/5000000000), (-367187500/5844648159), 2⟩],
   (-83684314000000000/436598589591600687)⟩

theorem checked6 : input6.check 16 strip228Cell6 strip228Box1.domain := by decide +kernel

def input7 : CountLeafInput :=
  ⟨(29/32),
   [0],
   [⟨4, (19/70), (229/840), (1/4), (694620791/2500000000), (8906130529/5000000000), (-367187500/5844648159), 2⟩],
   [⟨4, (19/70), (229/840), (1/2), (5310133337/10000000000), (8906130529/5000000000), (5800000000000000000000/74811496452018702874113), 2⟩],
   (5059645917897747561/14363701484920000000)⟩

theorem checked7 : input7.check 16 strip228Cell7 strip228Box1.domain := by decide +kernel

def input8 : CountLeafInput :=
  ⟨(11/16),
   [(3/2)],
   [⟨5, (1086176307824127/4000000000000000), (229/840), (-1/2), (-252627621/625000000), (8906130529/5000000000), (5800000000000000000000/74811496452018702874113), 2⟩],
   [⟨5, (1086176307824127/4000000000000000), (229/840), 0, (1468179379/10000000000), (8906130529/5000000000), (26800000000000000000000/74811496452018702874113), 3⟩],
   (275354879885591704000000000000000000000/782011063206878314432492968046716450007)⟩

theorem checked8 : input8.check 16 strip228Cell8 strip228Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip228Box1.domain 16)
  | 5 => some ⟨strip228Cell5, input5.certify checked5⟩
  | 6 => some ⟨strip228Cell6, input6.certify checked6⟩
  | 7 => some ⟨strip228Cell7, input7.certify checked7⟩
  | 8 => some ⟨strip228Cell8, input8.certify checked8⟩
  | _ => none

theorem covers1 : strip228Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step16.Leaves.Strip228
