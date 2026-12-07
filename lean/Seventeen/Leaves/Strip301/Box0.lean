module

public import Seventeen.CountPlacement.Strip301

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip301

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(9/8),
   [0],
   [⟨5, (43/120), (151/420), (1/4), (290133919/1000000000), (19785169897/10000000000), (-181000000000000000000000/415488567800659885318479), 3⟩],
   [⟨5, (43/120), (151/420), (1/2), (1385083379/2500000000), (19785169897/10000000000), (-128500000000000000000000/415488567800659885318479), 2⟩],
   (-4868427597870033791250793550433227943/5128240981686237555800000000000000000)⟩

theorem checked0 : input0.check 17 strip301Cell0 strip301Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(57/64),
   [],
   [⟨6, (43/120), (151/420), (-1/2), (-1260530831/2500000000), (19785169897/10000000000), (-128500000000000000000000/415488567800659885318479), 2⟩],
   [⟨6, (43/120), (201/560), 0, 0, (9888984383/5000000000), (-5859375000000000000/113853438605548295269), 2⟩, ⟨6, (201/560), (151/420), 0, 0, (19785169897/10000000000), (-23500000000000000000000/415488567800659885318479), 2⟩],
   (-2455318305703125000/16317130396274392223)⟩

theorem checked1 : input1.check 17 strip301Cell1 strip301Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(57/64),
   [],
   [⟨6, (43/120), (201/560), 0, 0, (9888984383/5000000000), (-5859375000000000000/113853438605548295269), 2⟩, ⟨6, (201/560), (151/420), 0, 0, (19785169897/10000000000), (-23500000000000000000000/415488567800659885318479), 2⟩],
   [⟨6, (43/120), (151/420), (1/4), (9624419/39062500), (19785169897/10000000000), (3625000000000000000000/51936070985918234279493), 2⟩],
   (227401500000/793830040003)⟩

theorem checked2 : input2.check 17 strip301Cell2 strip301Box0.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(57/64),
   [0],
   [⟨6, (43/120), (151/420), (1/4), (9624419/39062500), (19785169897/10000000000), (3625000000000000000000/51936070985918234279493), 2⟩],
   [⟨6, (43/120), (151/420), (1/2), (994776351/2000000000), (19785169897/10000000000), (10187500000000000000000/51936070985918234279493), 2⟩],
   (83779500000/113404291429)⟩

theorem checked3 : input3.check 17 strip301Cell3 strip301Box0.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(45/64),
   [(3/2)],
   [⟨7, (43/120), (151/420), (-1/2), (-4332088233/10000000000), (19785169897/10000000000), (10187500000000000000000/51936070985918234279493), 2⟩],
   [⟨7, (43/120), (151/420), 0, (113203331/1000000000), (19785169897/10000000000), (23312500000000000000000/51936070985918234279493), 3⟩],
   (4958014101246369477/4961437750018750000)⟩

theorem checked4 : input4.check 17 strip301Cell4 strip301Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip301Box0.domain 17)
  | 0 => some ⟨strip301Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip301Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip301Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip301Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip301Cell4, input4.certify checked4⟩
  | _ => none

theorem covers0 : strip301Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip301
