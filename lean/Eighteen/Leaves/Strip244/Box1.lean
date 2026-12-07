module

public import Eighteen.CountPlacement.Strip244

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Eighteen.Leaves.Strip244

open Sharp.Eighteen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input4 : CountLeafInput :=
  ⟨(29/32),
   [],
   [⟨5, (61/210), (7/24), (-1/2), (-4734402943/10000000000), (2410507597/1250000000), (-1250000000000000000000/3214010128974115471161), 3⟩],
   [⟨5, (61/210), (7/24), 0, (3670477/250000000), (2410507597/1250000000), (-1250000000000000000000/9642030386922346413483), 2⟩],
   (-87666757272047891442453994098044451/196064802187701374375000000000000000)⟩

theorem checked4 : input4.check 18 strip244Cell4 strip244Box1.domain := by decide +kernel

def input5 : CountLeafInput :=
  ⟨(29/32),
   [],
   [⟨5, (61/210), (7/24), 0, (3670477/250000000), (2410507597/1250000000), (-1250000000000000000000/9642030386922346413483), 2⟩],
   [⟨5, (61/210), (7/24), (1/8), (1404268713/10000000000), (2410507597/1250000000), (-625000000000000000000/9642030386922346413483), 2⟩],
   (-64098708609375000/313703683500322199)⟩

theorem checked5 : input5.check 18 strip244Cell5 strip244Box1.domain := by decide +kernel

def input6 : CountLeafInput :=
  ⟨(29/32),
   [],
   [⟨5, (61/210), (7/24), (1/8), (1404268713/10000000000), (2410507597/1250000000), (-625000000000000000000/9642030386922346413483), 2⟩],
   [⟨5, (61/210), (7/24), (1/4), (2667011013/10000000000), (2410507597/1250000000), 0, 2⟩],
   (1885038750000/41262435677543)⟩

theorem checked6 : input6.check 18 strip244Cell6 strip244Box1.domain := by decide +kernel

def input7 : CountLeafInput :=
  ⟨(29/32),
   [0],
   [⟨5, (61/210), (7/24), (1/4), (2667011013/10000000000), (2410507597/1250000000), 0, 2⟩],
   [⟨5, (61/210), (7/24), (1/2), (2593601471/5000000000), (2410507597/1250000000), (6250000000000000000/48210151945229697027), 2⟩],
   (866365086671058303/2705733487052000000)⟩

theorem checked7 : input7.check 18 strip244Cell7 strip244Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip244Box1.domain 18)
  | 4 => some ⟨strip244Cell4, input4.certify checked4⟩
  | 5 => some ⟨strip244Cell5, input5.certify checked5⟩
  | 6 => some ⟨strip244Cell6, input6.certify checked6⟩
  | 7 => some ⟨strip244Cell7, input7.certify checked7⟩
  | _ => none

theorem covers1 : strip244Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Eighteen.Leaves.Strip244
