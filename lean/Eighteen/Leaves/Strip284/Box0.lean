module

public import Eighteen.CountPlacement.Strip284

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Eighteen.Leaves.Strip284

open Sharp.Eighteen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(9/8),
   [0],
   [⟨5, (71/210), (19/56), (1/4), (584419349/2000000000), (20087499921/10000000000), (-1250000000000000000000/2929427071147523633631), 3⟩],
   [⟨5, (71/210), (19/56), (1/2), (5542802829/10000000000), (20087499921/10000000000), (-2656250000000000000000/8788281213442570900893), 2⟩],
   (-1179287259984840150359345230458524323731/1212523813803641240105000000000000000000)⟩

theorem checked0 : input0.check 18 strip284Cell0 strip284Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(57/64),
   [],
   [⟨6, (71/210), (19/56), (-1/2), (-4994219231/10000000000), (20087499921/10000000000), (-2656250000000000000000/8788281213442570900893), 2⟩],
   [⟨6, (71/210), (569/1680), 0, 0, (20078910019/10000000000), (-250000000000000000000/5205643337426834916383), 2⟩, ⟨6, (569/1680), (19/56), 0, 0, (20087499921/10000000000), (-156250000000000000000/2929427071147523633631), 2⟩],
   (-35503579278562500000/242504762760728248021)⟩

theorem checked1 : input1.check 18 strip284Cell1 strip284Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(57/64),
   [],
   [⟨6, (71/210), (569/1680), 0, 0, (20078910019/10000000000), (-250000000000000000000/5205643337426834916383), 2⟩, ⟨6, (569/1680), (19/56), 0, 0, (20087499921/10000000000), (-156250000000000000000/2929427071147523633631), 2⟩],
   [⟨6, (71/210), (19/56), (1/4), (251091227/1000000000), (20087499921/10000000000), (125000000000000000000/1757656243060159523851), 2⟩],
   (7225981875000/23343202259239)⟩

theorem checked2 : input2.check 18 strip284Cell2 strip284Box0.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(57/64),
   [0],
   [⟨6, (71/210), (19/56), (1/4), (251091227/1000000000), (20087499921/10000000000), (125000000000000000000/1757656243060159523851), 2⟩],
   [⟨6, (71/210), (19/56), (1/2), (2509480363/5000000000), (20087499921/10000000000), (31250000000000000000/159786931187287229441), 3⟩],
   (18222041250000/23343202259239)⟩

theorem checked3 : input3.check 18 strip284Cell3 strip284Box0.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(23/32),
   [(3/2)],
   [⟨7, (71/210), (19/56), (-1/2), (-2134126299/5000000000), (20087499921/10000000000), (31250000000000000000/159786931187287229441), 3⟩],
   [⟨7, (71/210), (19/56), 0, (603910907/5000000000), (20087499921/10000000000), (781250000000000000000/1757656243060159523851), 3⟩],
   (20069806952904038253/18674561807391200000)⟩

theorem checked4 : input4.check 18 strip284Cell4 strip284Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip284Box0.domain 18)
  | 0 => some ⟨strip284Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip284Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip284Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip284Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip284Cell4, input4.certify checked4⟩
  | _ => none

theorem covers0 : strip284Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Eighteen.Leaves.Strip284
