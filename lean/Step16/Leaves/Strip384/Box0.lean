module

public import Step16.CountPlacement.Strip384

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip384

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(61/64),
   [],
   [⟨7, (16/35), (11/24), (-1/2), (-2521282917/5000000000), (4982608643/2500000000), (-3125000000/7473912963), 3⟩],
   [⟨7, (16/35), (1537/3360), 0, 0, (9963707883/5000000000), (-16750000000/104618932761), 2⟩, ⟨7, (1537/3360), (769/1680), 0, 0, (19928429197/10000000000), (-17000000000/104624253279), 2⟩, ⟨7, (769/1680), (513/1120), 0, 0, (9964717733/5000000000), (-2875000000/17438256031), 2⟩, ⟨7, (513/1120), (11/24), 0, 0, (4982608643/2500000000), (-1250000000/7473912963), 2⟩],
   (-38706799405684125133032642026222157/78722603162925268750000000000000000)⟩

theorem checked0 : input0.check 16 strip384Cell0 strip384Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(61/64),
   [],
   [⟨7, (16/35), (1537/3360), 0, 0, (9963707883/5000000000), (-16750000000/104618932761), 2⟩, ⟨7, (1537/3360), (769/1680), 0, 0, (19928429197/10000000000), (-17000000000/104624253279), 2⟩, ⟨7, (769/1680), (513/1120), 0, 0, (9964717733/5000000000), (-2875000000/17438256031), 2⟩, ⟨7, (513/1120), (11/24), 0, 0, (4982608643/2500000000), (-1250000000/7473912963), 2⟩],
   [⟨7, (16/35), (11/24), (1/2), (4964097601/10000000000), (4982608643/2500000000), (5000000000000000000000/59791303716014947825929), 2⟩],
   (56725703125/189300754096)⟩

theorem checked1 : input1.check 16 strip384Cell1 strip384Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(49/64),
   [1],
   [⟨8, (16/35), (11/24), (-1/2), (-4760119199/10000000000), (4982608643/2500000000), (5000000000000000000000/59791303716014947825929), 2⟩],
   [⟨8, (16/35), (11/24), 0, (4017391/78125000), (4982608643/2500000000), (20000000000000000000000/59791303716014947825929), 3⟩],
   (1710454056238870481/3188223226880000000)⟩

theorem checked2 : input2.check 16 strip384Cell2 strip384Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip384Box0.domain 16)
  | 0 => some ⟨strip384Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip384Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip384Cell2, input2.certify checked2⟩
  | _ => none

theorem covers0 : strip384Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip384
