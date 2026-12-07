module

public import Step16.CountPlacement.Strip299

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip299

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(33/32),
   [],
   [⟨5, (299/840), (5/14), (-1/2), (-4627767893/10000000000), (383325939/200000000), (-21250000000/33541019659), 3⟩],
   [⟨5, (299/840), (5/14), 0, (6211851/2500000000), (383325939/200000000), (-12500000000/33541019659), 3⟩],
   (-25095940844975970275582704344507412801/22990124975106868848343750000000000000)⟩

theorem checked0 : input0.check 16 strip299Cell0 strip299Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(33/32),
   [],
   [⟨5, (299/840), (5/14), 0, (6211851/2500000000), (383325939/200000000), (-12500000000/33541019659), 3⟩],
   [⟨5, (299/840), (5/14), (1/8), (1268678847/10000000000), (383325939/200000000), (-10312500000/33541019659), 2⟩],
   (-671092449074600000000/735683999203419803147)⟩

theorem checked1 : input1.check 16 strip299Cell1 strip299Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(33/32),
   [(-1/4), (5319/4096)],
   [⟨5, (299/840), (5/14), (1/8), (1268678847/10000000000), (383325939/200000000), (-10312500000/33541019659), 2⟩],
   [⟨5, (299/840), (5/14), (1/4), (317211803/1250000000), (383325939/200000000), (-8125000000/33541019659), 2⟩],
   (-536493121278537500000/735683999203419803147)⟩

theorem checked2 : input2.check 16 strip299Cell2 strip299Box0.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(33/32),
   [0],
   [⟨5, (299/840), (5/14), (1/4), (317211803/1250000000), (383325939/200000000), (-8125000000/33541019659), 2⟩],
   [⟨5, (299/840), (5/14), (1/2), (320693251/625000000), (383325939/200000000), (-3750000000/33541019659), 2⟩],
   (-34102281335718226258265379/56591076861801523319000000)⟩

theorem checked3 : input3.check 16 strip299Cell3 strip299Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip299Box0.domain 16)
  | 0 => some ⟨strip299Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip299Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip299Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip299Cell3, input3.certify checked3⟩
  | _ => none

theorem covers0 : strip299Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip299
