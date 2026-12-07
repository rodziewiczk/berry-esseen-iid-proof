module

public import Step15.CountPlacement.Strip251

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip251

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input66 : CountLeafInput :=
  ⟨(23/32),
   [(3/2)],
   [⟨5, (251/840), (3/10), (-1/2), (-1109604951/2500000000), (354964787/200000000), 0, 2⟩],
   [⟨5, (251/840), (3/10), (-1/4), (-1713379437/10000000000), (354964787/200000000), (15625000000000000000/110926495934203445091), 2⟩],
   (377007750000000/676712561730239)⟩

theorem checked66 : input66.check 15 strip251Cell66 strip251Box7.domain := by decide +kernel

def input67 : CountLeafInput :=
  ⟨(23/32),
   [],
   [⟨5, (251/840), (3/10), (-1/4), (-1713379437/10000000000), (354964787/200000000), (15625000000000000000/110926495934203445091), 2⟩],
   [⟨5, (251/840), (3/10), 0, (955449427/10000000000), (354964787/200000000), (31250000000000000000/110926495934203445091), 3⟩],
   (728881650000000/676712561730239)⟩

theorem checked67 : input67.check 15 strip251Cell67 strip251Box7.domain := by decide +kernel

def input68 : CountLeafInput :=
  ⟨(23/32),
   [],
   [⟨5, (251/840), (3/10), 0, (955449427/10000000000), (354964787/200000000), (31250000000000000000/110926495934203445091), 3⟩],
   [⟨5, (251/840), (3/10), (1/2), (5928558481/10000000000), (354964787/200000000), (62500000000000000000/110926495934203445091), 4⟩],
   (18916779475548814419/12171089239752500000)⟩

theorem checked68 : input68.check 15 strip251Cell68 strip251Box7.domain := by decide +kernel

def lookup7 : ℕ → Option (CertifiedRectangle strip251Box7.domain 15)
  | 66 => some ⟨strip251Cell66, input66.certify checked66⟩
  | 67 => some ⟨strip251Cell67, input67.certify checked67⟩
  | 68 => some ⟨strip251Cell68, input68.certify checked68⟩
  | _ => none

theorem covers7 : strip251Box7.checkLeaves lookup7 := by decide +kernel

end Sharp.Step15.Leaves.Strip251
