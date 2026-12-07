module

public import Seventeen.CountPlacement.Strip236

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip236

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input4 : CountLeafInput :=
  ⟨(51/64),
   [(5/4)],
   [⟨5, (59/210), (79/280), (-3/4), (-895797463/1250000000), (9277864127/5000000000), (-38250000000000000000000/129890097746570878093531), 2⟩],
   [⟨5, (59/210), (79/280), (-1/2), (-4636766127/10000000000), (9277864127/5000000000), (-20750000000000000000000/129890097746570878093531), 2⟩],
   (-40108103889901651592251061429735746117/73987217252518629259100000000000000000)⟩

theorem checked4 : input4.check 17 strip236Cell4 strip236Box1.domain := by decide +kernel

def input5 : CountLeafInput :=
  ⟨(51/64),
   [(3/2)],
   [⟨5, (59/210), (79/280), (-1/2), (-4636766127/10000000000), (9277864127/5000000000), (-20750000000000000000000/129890097746570878093531), 2⟩],
   [⟨5, (59/210), (79/280), (-1/4), (-1026100739/5000000000), (9277864127/5000000000), (-3250000000000000000000/129890097746570878093531), 2⟩],
   (-38273941541171875000/739872172525186292591)⟩

theorem checked5 : input5.check 17 strip236Cell5 strip236Box1.domain := by decide +kernel

def input6 : CountLeafInput :=
  ⟨(51/64),
   [],
   [⟨5, (59/210), (79/280), (-1/4), (-1026100739/5000000000), (9277864127/5000000000), (-3250000000000000000000/129890097746570878093531), 2⟩],
   [⟨5, (59/210), (79/280), 0, (67549671/1250000000), (9277864127/5000000000), (142500000000000000000/1298900977754641204489), 2⟩],
   (39576874112741448441/114407922447580000000)⟩

theorem checked6 : input6.check 17 strip236Cell6 strip236Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip236Box1.domain 17)
  | 4 => some ⟨strip236Cell4, input4.certify checked4⟩
  | 5 => some ⟨strip236Cell5, input5.certify checked5⟩
  | 6 => some ⟨strip236Cell6, input6.certify checked6⟩
  | _ => none

theorem covers1 : strip236Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip236
