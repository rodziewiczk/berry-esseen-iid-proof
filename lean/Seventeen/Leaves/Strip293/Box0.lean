module

public import Seventeen.CountPlacement.Strip293

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip293

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(69/64),
   [(-1/4), (10477/8192)],
   [⟨5, (293/840), (7/20), 0, (23150327/1000000000), (491649011/250000000), (-500000000000000000000/1035050549418139042701), 3⟩],
   [⟨5, (293/840), (7/20), (1/4), (2730068607/10000000000), (491649011/250000000), (-7000000000000000000000/19665960438944641811319), 3⟩],
   (-2975693889807145926883257578155410005909/2728727793148714846527500000000000000000)⟩

theorem checked0 : input0.check 17 strip293Cell0 strip293Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(69/64),
   [0],
   [⟨5, (293/840), (7/20), (1/4), (2730068607/10000000000), (491649011/250000000), (-7000000000000000000000/19665960438944641811319), 3⟩],
   [⟨5, (293/840), (7/20), (1/2), (2672064433/5000000000), (491649011/250000000), (-500000000000000000000/2185106715438293534591), 2⟩],
   (-40295404285625000000/57446900908393996769)⟩

theorem checked1 : input1.check 17 strip293Cell1 strip293Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(55/64),
   [],
   [⟨6, (293/840), (7/20), (-1/2), (-2505769207/5000000000), (491649011/250000000), (-500000000000000000000/2185106715438293534591), 2⟩],
   [⟨6, (293/840), (7/20), 0, (5638639/1250000000), (491649011/250000000), (31250000000000000000/1229122527692032320809), 2⟩],
   (98859810000000/763841295479903)⟩

theorem checked2 : input2.check 17 strip293Cell2 strip293Box0.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(55/64),
   [],
   [⟨6, (293/840), (7/20), 0, (5638639/1250000000), (491649011/250000000), (31250000000000000000/1229122527692032320809), 2⟩],
   [⟨6, (293/840), (7/20), (1/4), (129038127/500000000), (491649011/250000000), (187500000000000000000/1229122527692032320809), 2⟩],
   (450733710000000/763841295479903)⟩

theorem checked3 : input3.check 17 strip293Cell3 strip293Box0.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(55/64),
   [0],
   [⟨6, (293/840), (7/20), (1/4), (129038127/500000000), (491649011/250000000), (187500000000000000000/1229122527692032320809), 2⟩],
   [⟨6, (293/840), (7/20), (1/2), (633472783/1250000000), (491649011/250000000), (31250000000000000000/111738411608366574619), 3⟩],
   (802607610000000/763841295479903)⟩

theorem checked4 : input4.check 17 strip293Cell4 strip293Box0.domain := by decide +kernel

def input5 : CountLeafInput :=
  ⟨(11/16),
   [(3/2)],
   [⟨7, (293/840), (7/20), (-1/2), (-124295601/312500000), (491649011/250000000), (31250000000000000000/111738411608366574619), 3⟩],
   [⟨7, (293/840), (7/20), 0, (1575144481/10000000000), (491649011/250000000), (93750000000000000000/175588932527433188687), 4⟩],
   (517071981502262525031/477400809674939375000)⟩

theorem checked5 : input5.check 17 strip293Cell5 strip293Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip293Box0.domain 17)
  | 0 => some ⟨strip293Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip293Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip293Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip293Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip293Cell4, input4.certify checked4⟩
  | 5 => some ⟨strip293Cell5, input5.certify checked5⟩
  | _ => none

theorem covers0 : strip293Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip293
