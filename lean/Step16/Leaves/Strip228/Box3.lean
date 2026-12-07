module

public import Step16.CountPlacement.Strip228

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip228

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input20 : CountLeafInput :=
  ⟨(29/32),
   [],
   [⟨4, (19/70), (229/840), (-1/2), (-4503935127/10000000000), (8906130529/5000000000), (-2828125000/5844648159), 3⟩],
   [⟨4, (19/70), (229/840), 0, (269021641/10000000000), (8906130529/5000000000), (-62500000/307613061), 2⟩],
   (-520886772376398602680595021818317117/753833174153762472500000000000000000)⟩

theorem checked20 : input20.check 16 strip228Cell20 strip228Box3.domain := by decide +kernel

def input21 : CountLeafInput :=
  ⟨(29/32),
   [],
   [⟨4, (19/70), (229/840), 0, (269021641/10000000000), (8906130529/5000000000), (-62500000/307613061), 2⟩],
   [⟨4, (19/70), (229/840), (1/8), (1517899319/10000000000), (8906130529/5000000000), (-777343750/5844648159), 2⟩],
   (-20921078500000000/47610516262342893)⟩

theorem checked21 : input21.check 16 strip228Cell21 strip228Box3.domain := by decide +kernel

def input22 : CountLeafInput :=
  ⟨(29/32),
   [],
   [⟨4, (19/70), (229/840), (1/8), (1517899319/10000000000), (8906130529/5000000000), (-777343750/5844648159), 2⟩],
   [⟨4, (19/70), (229/840), (3/16), (2147108643/10000000000), (8906130529/5000000000), (-572265625/5844648159), 2⟩],
   (-191258138626953125/603066539323009978)⟩

theorem checked22 : input22.check 16 strip228Cell22 strip228Box3.domain := by decide +kernel

def input23 : CountLeafInput :=
  ⟨(11/16),
   [(5/4)],
   [⟨5, (19/70), (457/1680), (-13/16), (-1496262623/2000000000), (8900041721/5000000000), (-432812500/4672521903), 2⟩],
   [⟨5, (19/70), (457/1680), (-3/4), (-338719833/500000000), (8900041721/5000000000), (-268750000/4672521903), 2⟩],
   (-21016203210666015625/110148483270967588778)⟩

theorem checked23 : input23.check 16 strip228Cell23 strip228Box3.domain := by decide +kernel

def input24 : CountLeafInput :=
  ⟨(11/16),
   [(5/4)],
   [⟨5, (457/1680), (229/840), (-13/16), (-3746957087/5000000000), (8906130529/5000000000), (-572265625/5844648159), 2⟩],
   [⟨5, (457/1680), (229/840), (-3/4), (-848644491/1250000000), (8906130529/5000000000), (-367187500/5844648159), 2⟩],
   (-109495749773812500000/521765514798084875873)⟩

theorem checked24 : input24.check 16 strip228Cell24 strip228Box3.domain := by decide +kernel

def input25 : CountLeafInput :=
  ⟨(11/16),
   [1],
   [⟨5, (19/70), (229/840), (-3/4), (-1378497187/2000000000), (8906130529/5000000000), (-367187500/5844648159), 2⟩],
   [⟨5, (19/70), (229/840), (-1/2), (-1015258771/2500000000), (8906130529/5000000000), (5800000000000000000000/74811496452018702874113), 2⟩],
   (10197549009107012861/28727402969840000000)⟩

theorem checked25 : input25.check 16 strip228Cell25 strip228Box3.domain := by decide +kernel

def input26 : CountLeafInput :=
  ⟨(11/16),
   [(3/2)],
   [⟨5, (2171752132441227/8000000000000000), (229/840), (-1/2), (-506797929/1250000000), (8906130529/5000000000), (5800000000000000000000/74811496452018702874113), 2⟩],
   [⟨5, (2171752132441227/8000000000000000), (229/840), 0, (291377327/2000000000), (8906130529/5000000000), (26800000000000000000000/74811496452018702874113), 3⟩],
   (3329811921341065424000000000000000000000/9381691927349899166997951003857045053881)⟩

theorem checked26 : input26.check 16 strip228Cell26 strip228Box3.domain := by decide +kernel

def lookup3 : ℕ → Option (CertifiedRectangle strip228Box3.domain 16)
  | 20 => some ⟨strip228Cell20, input20.certify checked20⟩
  | 21 => some ⟨strip228Cell21, input21.certify checked21⟩
  | 22 => some ⟨strip228Cell22, input22.certify checked22⟩
  | 23 => some ⟨strip228Cell23, input23.certify checked23⟩
  | 24 => some ⟨strip228Cell24, input24.certify checked24⟩
  | 25 => some ⟨strip228Cell25, input25.certify checked25⟩
  | 26 => some ⟨strip228Cell26, input26.certify checked26⟩
  | _ => none

theorem covers3 : strip228Box3.checkLeaves lookup3 := by decide +kernel

end Sharp.Step16.Leaves.Strip228
