module

public import Eighteen.CountPlacement.Strip278

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Eighteen.Leaves.Strip278

open Sharp.Eighteen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(69/64),
   [(-1/4), (10477/8192)],
   [⟨5, (139/420), (93/280), 0, (60707677/2000000000), (9991035523/5000000000), (-4281250000000000000000/8742156080905631930931), 3⟩],
   [⟨5, (139/420), (93/280), (1/4), (2790712249/10000000000), (9991035523/5000000000), (-1062500000000000000000/2914052026968543976977), 3⟩],
   (-49782840099791822471446292489447912121/42171260788966748332000000000000000000)⟩

theorem checked0 : input0.check 18 strip278Cell0 strip278Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(69/64),
   [0],
   [⟨5, (139/420), (93/280), (1/4), (2790712249/10000000000), (9991035523/5000000000), (-1062500000000000000000/2914052026968543976977), 3⟩],
   [⟨5, (139/420), (93/280), (1/2), (5393817509/10000000000), (9991035523/5000000000), (-2093750000000000000000/8742156080905631930931), 2⟩],
   (-8144950531200000000/10542815197241687083)⟩

theorem checked1 : input1.check 18 strip278Cell1 strip278Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(55/64),
   [],
   [⟨6, (139/420), (93/280), (-1/2), (-2483681151/5000000000), (9991035523/5000000000), (-2093750000000000000000/8742156080905631930931), 2⟩],
   [⟨6, (139/420), (93/280), 0, (36902843/5000000000), (9991035523/5000000000), (6250000000000000000/582810405517589851833), 2⟩],
   (942519375000/11487153041671)⟩

theorem checked2 : input2.check 18 strip278Cell2 strip278Box0.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(55/64),
   [],
   [⟨6, (139/420), (93/280), 0, (36902843/5000000000), (9991035523/5000000000), (6250000000000000000/582810405517589851833), 2⟩],
   [⟨6, (139/420), (93/280), (1/4), (1304285871/5000000000), (9991035523/5000000000), (12500000000000000000/92022695608040502921), 2⟩],
   (157086562500/280174464431)⟩

theorem checked3 : input3.check 18 strip278Cell3 strip278Box0.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(55/64),
   [0],
   [⟨6, (139/420), (93/280), (1/4), (1304285871/5000000000), (9991035523/5000000000), (12500000000000000000/92022695608040502921), 2⟩],
   [⟨6, (139/420), (93/280), (1/2), (2550339649/5000000000), (9991035523/5000000000), (456250000000000000000/1748431216552769555499), 3⟩],
   (11938578750000/11487153041671)⟩

theorem checked4 : input4.check 18 strip278Cell4 strip278Box0.domain := by decide +kernel

def input5 : CountLeafInput :=
  ⟨(11/16),
   [(3/2)],
   [⟨7, (139/420), (93/280), (-1/2), (-99598789/250000000), (9991035523/5000000000), (456250000000000000000/1748431216552769555499), 3⟩],
   [⟨7, (139/420), (93/280), 0, (1563473213/10000000000), (9991035523/5000000000), (81250000000000000000/158948292413888141409), 4⟩],
   (51879117808571752251/45948612166684000000)⟩

theorem checked5 : input5.check 18 strip278Cell5 strip278Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip278Box0.domain 18)
  | 0 => some ⟨strip278Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip278Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip278Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip278Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip278Cell4, input4.certify checked4⟩
  | 5 => some ⟨strip278Cell5, input5.certify checked5⟩
  | _ => none

theorem covers0 : strip278Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Eighteen.Leaves.Strip278
