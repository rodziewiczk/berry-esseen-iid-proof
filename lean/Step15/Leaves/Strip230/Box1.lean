module

public import Step15.CountPlacement.Strip230

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip230

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input5 : CountLeafInput :=
  ⟨(27/32),
   [(5/4)],
   [⟨4, (23/84), (11/40), (-3/4), (-216084627/312500000), (8646711803/5000000000), (-4375000000000000000000/8646711801069263179109), 3⟩],
   [⟨4, (23/84), (11/40), (-1/2), (-1151142561/2500000000), (8646711803/5000000000), (-3125000000000000000000/8646711801069263179109), 3⟩],
   (-5227402108895361763368183774013041/4792056509969374100000000000000000)⟩

theorem checked5 : input5.check 15 strip230Cell5 strip230Box1.domain := by decide +kernel

def input6 : CountLeafInput :=
  ⟨(27/32),
   [1],
   [⟨4, (23/84), (11/40), (-1/2), (-1151142561/2500000000), (8646711803/5000000000), (-3125000000000000000000/8646711801069263179109), 3⟩],
   [⟨4, (23/84), (11/40), (-3/8), (-425046141/1250000000), (8646711803/5000000000), (-2500000000000000000000/8646711801069263179109), 2⟩],
   (-43409709843750000/47920565099693741)⟩

theorem checked6 : input6.check 15 strip230Cell6 strip230Box1.domain := by decide +kernel

def input7 : CountLeafInput :=
  ⟨(27/32),
   [],
   [⟨4, (23/84), (11/40), (-3/8), (-425046141/1250000000), (8646711803/5000000000), (-2500000000000000000000/8646711801069263179109), 2⟩],
   [⟨4, (23/84), (11/40), (-1/4), (-33917941/156250000), (8646711803/5000000000), (-1875000000000000000000/8646711801069263179109), 2⟩],
   (-45661565425503357/65824952060018875)⟩

theorem checked7 : input7.check 15 strip230Cell7 strip230Box1.domain := by decide +kernel

def input8 : CountLeafInput :=
  ⟨(27/32),
   [],
   [⟨4, (1027530828341/3750000000000), (11/40), (-1/4), (-1070313557/5000000000), (8646711803/5000000000), (-1875000000000000000000/8646711801069263179109), 2⟩],
   [⟨4, (1027530828341/3750000000000), (11/40), 0, (370344827/10000000000), (8646711803/5000000000), (-625000000000000000000/8646711801069263179109), 2⟩],
   (-14716067650395409176346669453463632015539/20815837777905326638856016584119587013475)⟩

theorem checked8 : input8.check 15 strip230Cell8 strip230Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip230Box1.domain 15)
  | 5 => some ⟨strip230Cell5, input5.certify checked5⟩
  | 6 => some ⟨strip230Cell6, input6.certify checked6⟩
  | 7 => some ⟨strip230Cell7, input7.certify checked7⟩
  | 8 => some ⟨strip230Cell8, input8.certify checked8⟩
  | _ => none

theorem covers1 : strip230Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step15.Leaves.Strip230
