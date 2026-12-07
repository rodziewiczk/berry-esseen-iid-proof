module

public import Step15.CountPlacement.Strip327

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip327

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input1 : CountLeafInput :=
  ⟨(69/64),
   [(-1/4), (10477/8192)],
   [⟨5, (109/280), (41/105), 0, (94775857/10000000000), (9447311823/5000000000), (-60000000000000000000000/132262365506053847591303), 3⟩],
   [⟨5, (109/280), (41/105), (1/2), (5255456213/10000000000), (9447311823/5000000000), (-25000000000000000000000/132262365506053847591303), 2⟩],
   (-36567388960940383774631307185607053/66663378742960960750000000000000000)⟩

theorem checked1 : input1.check 15 strip327Cell1 strip327Box1.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(53/64),
   [],
   [⟨6, (109/280), (41/105), (-1/2), (-631640129/1250000000), (9447311823/5000000000), (-25000000000000000000000/132262365506053847591303), 2⟩],
   [⟨6, (109/280), (41/105), 0, (26087839/5000000000), (9447311823/5000000000), (9765625000000000000/129162466341014532237), 2⟩],
   (558530000000/2019590724103)⟩

theorem checked2 : input2.check 15 strip327Cell2 strip327Box1.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(53/64),
   [],
   [⟨6, (109/280), (41/105), 0, (26087839/5000000000), (9447311823/5000000000), (9765625000000000000/129162466341014532237), 2⟩],
   [⟨6, (109/280), (41/105), (1/2), (631645497/1250000000), (9447311823/5000000000), (4882812500000000000/14351385149001614693), 3⟩],
   (26358188094978361097/75734652153862500000)⟩

theorem checked3 : input3.check 15 strip327Cell3 strip327Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip327Box1.domain 15)
  | 1 => some ⟨strip327Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip327Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip327Cell3, input3.certify checked3⟩
  | _ => none

theorem covers1 : strip327Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step15.Leaves.Strip327
