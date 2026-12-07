module

public import Eighteen.CountPlacement.Strip312

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Eighteen.Leaves.Strip312

open Sharp.Eighteen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(33/32),
   [],
   [⟨6, (13/35), (125/336), 0, 0, (20506578711/10000000000), (-3250000000000000000000/9569736731480071193901), 2⟩, ⟨6, (125/336), (313/840), 0, 0, (10256624291/5000000000), (-2750000000000000000000/7977374447181447822073), 2⟩],
   [⟨6, (13/35), (313/840), (1/2), (5045861311/10000000000), (10256624291/5000000000), (-7250000000000000000000/71796370024633030398657), 2⟩],
   (-13629889059427131429452652963662506179/45361587619504906640000000000000000000)⟩

theorem checked0 : input0.check 18 strip312Cell0 strip312Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(53/64),
   [],
   [⟨7, (13/35), (313/840), (-1/2), (-5018829219/10000000000), (10256624291/5000000000), (-7250000000000000000000/71796370024633030398657), 2⟩],
   [⟨7, (13/35), (313/840), 0, (143855823/10000000000), (10256624291/5000000000), (256250000000000000000/1794909250987479884257), 2⟩],
   (34908125000/62814271091)⟩

theorem checked1 : input1.check 18 strip312Cell1 strip312Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(53/64),
   [],
   [⟨7, (13/35), (313/840), 0, (143855823/10000000000), (10256624291/5000000000), (256250000000000000000/1794909250987479884257), 2⟩],
   [⟨7, (13/35), (313/840), (1/2), (5123342113/10000000000), (10256624291/5000000000), (693750000000000000000/1794909250987479884257), 3⟩],
   (2280555523844451553/2601249814592000000)⟩

theorem checked2 : input2.check 18 strip312Cell2 strip312Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip312Box0.domain 18)
  | 0 => some ⟨strip312Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip312Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip312Cell2, input2.certify checked2⟩
  | _ => none

theorem covers0 : strip312Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Eighteen.Leaves.Strip312
