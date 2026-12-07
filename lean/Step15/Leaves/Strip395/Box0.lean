module

public import Step15.CountPlacement.Strip395

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip395

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(29/32),
   [],
   [⟨7, (79/168), (33/70), (-1/2), (-101188801/200000000), (1933327469/1000000000), (-40000000000000000000000/135332922799217543653491), 2⟩],
   [⟨7, (79/168), (113/240), 0, 0, (9665970701/5000000000), (-312500000000000000000/9665970699733312218921), 2⟩, ⟨7, (113/240), (33/70), 0, 0, (1933327469/1000000000), (-5000000000000000000000/135332922799217543653491), 2⟩],
   (-2356548464597216286380721629092589913/28091494668975138156250000000000000000)⟩

theorem checked0 : input0.check 15 strip395Cell0 strip395Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(29/32),
   [],
   [⟨7, (79/168), (113/240), 0, 0, (9665970701/5000000000), (-312500000000000000000/9665970699733312218921), 2⟩, ⟨7, (113/240), (33/70), 0, 0, (1933327469/1000000000), (-5000000000000000000000/135332922799217543653491), 2⟩],
   [⟨7, (79/168), (33/70), (1/2), (4989986949/10000000000), (1933327469/1000000000), (15625000000000000000/70485897305397588483), 3⟩],
   (856214178173814537/1735199079179687500)⟩

theorem checked1 : input1.check 15 strip395Cell1 strip395Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip395Box0.domain 15)
  | 0 => some ⟨strip395Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip395Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip395Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step15.Leaves.Strip395
