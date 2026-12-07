module

public import Step15.CountPlacement.Strip251

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip251

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input63 : CountLeafInput :=
  ⟨(23/32),
   [1],
   [⟨5, (251/840), (3/10), (-1/2), (-1109604951/2500000000), (354964787/200000000), 0, 2⟩],
   [⟨5, (251/840), (3/10), (-1/4), (-1713379437/10000000000), (354964787/200000000), (15625000000000000000/110926495934203445091), 2⟩],
   (377007750000000/676712561730239)⟩

theorem checked63 : input63.check 15 strip251Cell63 strip251Box6.domain := by decide +kernel

def input64 : CountLeafInput :=
  ⟨(23/32),
   [2],
   [⟨5, (251/840), (3/10), (-1/4), (-1713379437/10000000000), (354964787/200000000), (15625000000000000000/110926495934203445091), 2⟩],
   [⟨5, (251/840), (3/10), 0, (955449427/10000000000), (354964787/200000000), (31250000000000000000/110926495934203445091), 3⟩],
   (728881650000000/676712561730239)⟩

theorem checked64 : input64.check 15 strip251Cell64 strip251Box6.domain := by decide +kernel

def input65 : CountLeafInput :=
  ⟨(23/32),
   [],
   [⟨5, (251/840), (3/10), 0, (955449427/10000000000), (354964787/200000000), (31250000000000000000/110926495934203445091), 3⟩],
   [⟨5, (251/840), (3/10), (1/2), (5928558481/10000000000), (354964787/200000000), (62500000000000000000/110926495934203445091), 4⟩],
   (651975820865004083553/422945351081399375000)⟩

theorem checked65 : input65.check 15 strip251Cell65 strip251Box6.domain := by decide +kernel

def lookup6 : ℕ → Option (CertifiedRectangle strip251Box6.domain 15)
  | 63 => some ⟨strip251Cell63, input63.certify checked63⟩
  | 64 => some ⟨strip251Cell64, input64.certify checked64⟩
  | 65 => some ⟨strip251Cell65, input65.certify checked65⟩
  | _ => none

theorem covers6 : strip251Box6.checkLeaves lookup6 := by decide +kernel

end Sharp.Step15.Leaves.Strip251
