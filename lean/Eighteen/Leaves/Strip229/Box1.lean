module

public import Eighteen.CountPlacement.Strip229

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Eighteen.Leaves.Strip229

open Sharp.Eighteen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input3 : CountLeafInput :=
  ⟨(53/64),
   [1],
   [⟨5, (229/840), (23/84), (-1/2), (-4650623093/10000000000), (1182403807/625000000), (-2500000000000000000/11035768864930147191), 2⟩],
   [⟨5, (229/840), (23/84), (-3/8), (-3394123529/10000000000), (1182403807/625000000), (-5312500000000000000/33107306594790441573), 2⟩],
   (-8330766000601229961804216219052480221/14738405239584634317607421875000000000)⟩

theorem checked3 : input3.check 18 strip229Cell3 strip229Box1.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(53/64),
   [(5/4)],
   [⟨5, (229/840), (23/84), (-3/8), (-3394123529/10000000000), (1182403807/625000000), (-5312500000000000000/33107306594790441573), 2⟩],
   [⟨5, (229/840), (23/84), (-5/16), (-276051623/1000000000), (1182403807/625000000), (-468750000000000000/3678589621643382397), 2⟩],
   (-667124734466039062500/1509212696533466554123)⟩

theorem checked4 : input4.check 18 strip229Cell4 strip229Box1.domain := by decide +kernel

def input5 : CountLeafInput :=
  ⟨(53/64),
   [],
   [⟨5, (229/840), (23/84), (-5/16), (-276051623/1000000000), (1182403807/625000000), (-468750000000000000/3678589621643382397), 2⟩],
   [⟨5, (229/840), (23/84), (-1/4), (-1062118117/5000000000), (1182403807/625000000), (-3125000000000000000/33107306594790441573), 2⟩],
   (-479598171356390625000/1509212696533466554123)⟩

theorem checked5 : input5.check 18 strip229Cell5 strip229Box1.domain := by decide +kernel

def input6 : CountLeafInput :=
  ⟨(53/64),
   [],
   [⟨5, (229/840), (23/84), (-1/4), (-1062118117/5000000000), (1182403807/625000000), (-3125000000000000000/33107306594790441573), 2⟩],
   [⟨5, (229/840), (23/84), 0, (216800137/5000000000), (1182403807/625000000), (62500000000000000000/1655365330111143312123), 2⟩],
   (209448750000/998507113259)⟩

theorem checked6 : input6.check 18 strip229Cell6 strip229Box1.domain := by decide +kernel

def input7 : CountLeafInput :=
  ⟨(53/64),
   [],
   [⟨5, (229/840), (23/84), 0, (216800137/5000000000), (1182403807/625000000), (62500000000000000000/1655365330111143312123), 2⟩],
   [⟨5, (229/840), (23/84), (1/8), (1710004063/10000000000), (1182403807/625000000), (15625000000000000000/150487757282831210193), 2⟩],
   (21616404605120861781/64902962361835000000)⟩

theorem checked7 : input7.check 18 strip229Cell7 strip229Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip229Box1.domain 18)
  | 3 => some ⟨strip229Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip229Cell4, input4.certify checked4⟩
  | 5 => some ⟨strip229Cell5, input5.certify checked5⟩
  | 6 => some ⟨strip229Cell6, input6.certify checked6⟩
  | 7 => some ⟨strip229Cell7, input7.certify checked7⟩
  | _ => none

theorem covers1 : strip229Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Eighteen.Leaves.Strip229
