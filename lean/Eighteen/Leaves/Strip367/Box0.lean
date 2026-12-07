module

public import Eighteen.CountPlacement.Strip367

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Eighteen.Leaves.Strip367

open Sharp.Eighteen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(69/64),
   [],
   [⟨7, (367/840), (46/105), 0, (13889241/10000000000), (10524994547/5000000000), (-6200000000000000000000/14734992363551557258833), 3⟩],
   [⟨7, (367/840), (46/105), (1/2), (648794653/1250000000), (10524994547/5000000000), (-300000000000000000000/1637221373727950806537), 2⟩],
   (-362092283083731710383229208804000995547/631997872180213226406400000000000000000)⟩

theorem checked0 : input0.check 18 strip367Cell0 strip367Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨8, (367/840), (46/105), (-1/2), (-5134924019/10000000000), (10524994547/5000000000), (-300000000000000000000/1637221373727950806537), 2⟩],
   [⟨8, (367/840), (7/16), 0, 0, (21046822801/10000000000), (15625000000000000000/263085285047568276601), 2⟩, ⟨8, (7/16), (46/105), 0, 0, (10524994547/5000000000), (100000000000000000000/1841874045815609851353), 2⟩],
   (3820345200000/17220331875373)⟩

theorem checked1 : input1.check 18 strip367Cell1 strip367Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨8, (367/840), (7/16), 0, 0, (21046822801/10000000000), (15625000000000000000/263085285047568276601), 2⟩, ⟨8, (7/16), (46/105), 0, 0, (10524994547/5000000000), (100000000000000000000/1841874045815609851353), 2⟩],
   [⟨8, (367/840), (46/105), (1/2), (616401051/1250000000), (10524994547/5000000000), (537500000000000000000/1841874045815609851353), 3⟩],
   (642745694691839114649/1076270742210812500000)⟩

theorem checked2 : input2.check 18 strip367Cell2 strip367Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip367Box0.domain 18)
  | 0 => some ⟨strip367Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip367Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip367Cell2, input2.certify checked2⟩
  | _ => none

theorem covers0 : strip367Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Eighteen.Leaves.Strip367
