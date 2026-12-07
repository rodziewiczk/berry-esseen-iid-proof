module

public import Step16.CountPlacement.Strip239

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip239

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(31/32),
   [],
   [⟨4, (239/840), (2/7), (-1/2), (-2199167601/5000000000), (18070158059/10000000000), (-9375000000/15811388299), 3⟩],
   [⟨4, (239/840), (2/7), 0, (121329893/5000000000), (18070158059/10000000000), (-5000000000/15811388299), 2⟩],
   (-8791402236524405936724720214446361997/8731743097270368554009375000000000000)⟩

theorem checked0 : input0.check 16 strip239Cell0 strip239Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(31/32),
   [],
   [⟨4, (239/840), (2/7), 0, (121329893/5000000000), (18070158059/10000000000), (-5000000000/15811388299), 2⟩],
   [⟨4, (239/840), (2/7), (1/8), (739112871/5000000000), (18070158059/10000000000), (-3906250000/15811388299), 2⟩],
   (-2279750655343000000000/2794157791126517937283)⟩

theorem checked1 : input1.check 16 strip239Cell1 strip239Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(31/32),
   [],
   [⟨4, (239/840), (2/7), (1/8), (739112871/5000000000), (18070158059/10000000000), (-3906250000/15811388299), 2⟩],
   [⟨4, (239/840), (2/7), (3/16), (2104344183/10000000000), (18070158059/10000000000), (-3359375000/15811388299), 2⟩],
   (-1986382152218078125000/2794157791126517937283)⟩

theorem checked2 : input2.check 16 strip239Cell2 strip239Box0.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(47/64),
   [1],
   [⟨5, (239/840), (2/7), (-13/16), (-3897567247/5000000000), (18070158059/10000000000), (-3359375000/15811388299), 2⟩],
   [⟨5, (239/840), (2/7), (-3/4), (-7134269151/10000000000), (18070158059/10000000000), (-2812500000/15811388299), 2⟩],
   (-127288409078931308049329271/178826098632097147986112000)⟩

theorem checked3 : input3.check 16 strip239Cell3 strip239Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip239Box0.domain 16)
  | 0 => some ⟨strip239Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip239Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip239Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip239Cell3, input3.certify checked3⟩
  | _ => none

theorem covers0 : strip239Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip239
