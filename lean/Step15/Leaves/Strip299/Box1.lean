module

public import Step15.CountPlacement.Strip299

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip299

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input1 : CountLeafInput :=
  ⟨(15/16),
   [(3/2)],
   [⟨5, (299/840), (5/14), (-3/4), (-445801253/625000000), (2319710903/1250000000), (-77500000000000000000000/129903810554108590083413), 3⟩],
   [⟨5, (299/840), (5/14), (-1/2), (-4912791301/10000000000), (2319710903/1250000000), (-60000000000000000000000/129903810554108590083413), 3⟩],
   (-602556157426717684439531809687427029/515186285186458058000000000000000000)⟩

theorem checked1 : input1.check 15 strip299Cell1 strip299Box1.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(15/16),
   [2],
   [⟨5, (299/840), (5/14), (-1/2), (-4912791301/10000000000), (2319710903/1250000000), (-60000000000000000000000/129903810554108590083413), 3⟩],
   [⟨5, (299/840), (599/1680), 0, 0, (18550798409/10000000000), (-24375000000000000000000/129855588859537436122297), 2⟩, ⟨5, (599/1680), (5/14), 0, 0, (2319710903/1250000000), (-25000000000000000000000/129903810554108590083413), 2⟩],
   (-283581310446925838886469/535793736593916380320000)⟩

theorem checked2 : input2.check 15 strip299Cell2 strip299Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip299Box1.domain 15)
  | 1 => some ⟨strip299Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip299Cell2, input2.certify checked2⟩
  | _ => none

theorem covers1 : strip299Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step15.Leaves.Strip299
