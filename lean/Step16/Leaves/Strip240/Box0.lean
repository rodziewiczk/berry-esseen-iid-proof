module

public import Step16.CountPlacement.Strip240

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip240

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(31/32),
   [],
   [⟨4, (2/7), (241/840), (-1/2), (-2192128923/5000000000), (18092668991/10000000000), (-57250000000/94986512187), 3⟩],
   [⟨4, (2/7), (241/840), 0, (61390109/2500000000), (18092668991/10000000000), (-31000000000/94986512187), 3⟩],
   (-23337707588998135769381667749897499/22534325055853955200000000000000000)⟩

theorem checked0 : input0.check 16 strip240Cell0 strip240Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(31/32),
   [],
   [⟨4, (2/7), (241/840), 0, (61390109/2500000000), (18092668991/10000000000), (-31000000000/94986512187), 3⟩],
   [⟨4, (2/7), (241/840), (1/8), (740020003/5000000000), (18092668991/10000000000), (-24437500000/94986512187), 2⟩],
   (-5947846327500000/7041976579954361)⟩

theorem checked1 : input1.check 16 strip240Cell1 strip240Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(31/32),
   [],
   [⟨4, (2/7), (241/840), (1/8), (740020003/5000000000), (18092668991/10000000000), (-24437500000/94986512187), 2⟩],
   [⟨4, (2/7), (241/840), (3/16), (2105927841/10000000000), (18092668991/10000000000), (-21156250000/94986512187), 2⟩],
   (-83589824583103125/112671625279269776)⟩

theorem checked2 : input2.check 16 strip240Cell2 strip240Box0.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(3/4),
   [1],
   [⟨5, (2/7), (241/840), (-13/16), (-3903162583/5000000000), (18092668991/10000000000), (-21156250000/94986512187), 2⟩],
   [⟨5, (2/7), (241/840), (-3/4), (-7149323577/10000000000), (18092668991/10000000000), (-17875000000/94986512187), 2⟩],
   (-3136027750326405994450289871/4506865011170791040000000000)⟩

theorem checked3 : input3.check 16 strip240Cell3 strip240Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip240Box0.domain 16)
  | 0 => some ⟨strip240Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip240Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip240Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip240Cell3, input3.certify checked3⟩
  | _ => none

theorem covers0 : strip240Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip240
