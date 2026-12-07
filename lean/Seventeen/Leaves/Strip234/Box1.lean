module

public import Seventeen.CountPlacement.Strip234

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip234

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input5 : CountLeafInput :=
  ⟨(25/32),
   [(5/4)],
   [⟨5, (39/140), (47/168), (-3/4), (-3576753017/5000000000), (18507885033/10000000000), (-13281250000000000000000/48583198205347936838631), 2⟩],
   [⟨5, (39/140), (47/168), (-1/2), (-183932431/400000000), (18507885033/10000000000), (-6718750000000000000000/48583198205347936838631), 2⟩],
   (-1261188077734438702015980989302941969/2707377637403031548150000000000000000)⟩

theorem checked5 : input5.check 17 strip234Cell5 strip234Box1.domain := by decide +kernel

def input6 : CountLeafInput :=
  ⟨(25/32),
   [1],
   [⟨5, (39/140), (47/168), (-1/2), (-183932431/400000000), (18507885033/10000000000), (-6718750000000000000000/48583198205347936838631), 2⟩],
   [⟨5, (39/140), (47/168), (-1/4), (-997504399/5000000000), (18507885033/10000000000), (-156250000000000000000/48583198205347936838631), 2⟩],
   (2765000000/87417738291)⟩

theorem checked6 : input6.check 17 strip234Cell6 strip234Box1.domain := by decide +kernel

def input7 : CountLeafInput :=
  ⟨(25/32),
   [],
   [⟨5, (39/140), (47/168), (-1/4), (-997504399/5000000000), (18507885033/10000000000), (-156250000000000000000/48583198205347936838631), 2⟩],
   [⟨5, (39/140), (47/168), 0, (152126743/2500000000), (18507885033/10000000000), (5125000000000000000000/38866558572946297809777), 2⟩],
   (50679211822315503/145696230485000000)⟩

theorem checked7 : input7.check 17 strip234Cell7 strip234Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip234Box1.domain 17)
  | 5 => some ⟨strip234Cell5, input5.certify checked5⟩
  | 6 => some ⟨strip234Cell6, input6.certify checked6⟩
  | 7 => some ⟨strip234Cell7, input7.certify checked7⟩
  | _ => none

theorem covers1 : strip234Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip234
