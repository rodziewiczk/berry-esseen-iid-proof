module

public import Eighteen.CountPlacement.Strip283

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Eighteen.Leaves.Strip283

open Sharp.Eighteen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(71/64),
   [0],
   [⟨5, (283/840), (71/210), (1/4), (579581101/2000000000), (4014056933/2000000000), (-3250000000000000000000/7805110702523826672547), 3⟩],
   [⟨5, (283/840), (71/210), (1/2), (1378901053/2500000000), (4014056933/2000000000), (-20500000000000000000000/70245996322714440052923), 2⟩],
   (-47216771416326481078040366674097804967/50335901990006100337812500000000000000)⟩

theorem checked0 : input0.check 18 strip283Cell0 strip283Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(57/64),
   [],
   [⟨6, (283/840), (71/210), (-1/2), (-4991623313/10000000000), (4014056933/2000000000), (-20500000000000000000000/70245996322714440052923), 2⟩],
   [⟨6, (283/840), (27/80), 0, 0, (20061623813/10000000000), (-250000000000000000000/6687207936352968037467), 2⟩, ⟨6, (27/80), (71/210), 0, 0, (4014056933/2000000000), (-1000000000000000000000/23415332107571480017641), 2⟩],
   (-17778650768156250000/161074886368019521081)⟩

theorem checked1 : input1.check 18 strip283Cell1 strip283Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(57/64),
   [],
   [⟨6, (283/840), (27/80), 0, 0, (20061623813/10000000000), (-250000000000000000000/6687207936352968037467), 2⟩, ⟨6, (27/80), (71/210), 0, 0, (4014056933/2000000000), (-1000000000000000000000/23415332107571480017641), 2⟩],
   [⟨6, (283/840), (71/210), (1/4), (504993021/2000000000), (4014056933/2000000000), (143750000000000000000/1756149908439505989949), 2⟩],
   (87130680000000/248348708134763)⟩

theorem checked2 : input2.check 18 strip283Cell2 strip283Box0.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(57/64),
   [0],
   [⟨6, (283/840), (71/210), (1/4), (504993021/2000000000), (4014056933/2000000000), (143750000000000000000/1756149908439505989949), 2⟩],
   [⟨6, (283/840), (71/210), (1/2), (1257602733/2500000000), (4014056933/2000000000), (362500000000000000000/1756149908439505989949), 3⟩],
   (204421980000000/248348708134763)⟩

theorem checked3 : input3.check 18 strip283Cell3 strip283Box0.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(45/64),
   [(3/2)],
   [⟨7, (283/840), (71/210), (-1/2), (-422450759/1000000000), (4014056933/2000000000), (362500000000000000000/1756149908439505989949), 3⟩],
   [⟨7, (283/840), (71/210), 0, (1263393757/10000000000), (4014056933/2000000000), (800000000000000000000/1756149908439505989949), 3⟩],
   (42003766362770408637/38804485646056718750)⟩

theorem checked4 : input4.check 18 strip283Cell4 strip283Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip283Box0.domain 18)
  | 0 => some ⟨strip283Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip283Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip283Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip283Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip283Cell4, input4.certify checked4⟩
  | _ => none

theorem covers0 : strip283Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Eighteen.Leaves.Strip283
