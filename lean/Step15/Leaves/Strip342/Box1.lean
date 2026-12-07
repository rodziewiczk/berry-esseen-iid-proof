module

public import Step15.CountPlacement.Strip342

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip342

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input3 : CountLeafInput :=
  ⟨(57/64),
   [],
   [⟨6, (57/140), (1369/3360), 0, 0, (19030215497/10000000000), (-244140625000000000000/4162859639142589069559), 2⟩, ⟨6, (1369/3360), (137/336), 0, 0, (1903238323/1000000000), (-8125000000000000000000/133226682603791138595331), 2⟩, ⟨6, (137/336), (457/1120), 0, 0, (2379317967/1250000000), (-8437500000000000000000/133241806139000075385491), 2⟩, ⟨6, (457/1120), (49/120), 0, 0, (9518348509/5000000000), (-625000000000000000000/9518348508029387674519), 2⟩],
   [⟨6, (57/140), (49/120), (1/2), (4933104157/10000000000), (9518348509/5000000000), (7812500000000000000/39659785458201404061), 2⟩],
   (15359575000000/23243492600409)⟩

theorem checked3 : input3.check 15 strip342Cell3 strip342Box1.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(45/64),
   [1],
   [⟨7, (57/140), (49/120), (-1/2), (-4412995097/10000000000), (9518348509/5000000000), (7812500000000000000/39659785458201404061), 2⟩],
   [⟨7, (57/140), (49/120), 0, (101997033/1000000000), (9518348509/5000000000), (54687500000000000000/118979356374604212183), 3⟩],
   (131945033202833487/188054147252500000)⟩

theorem checked4 : input4.check 15 strip342Cell4 strip342Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip342Box1.domain 15)
  | 3 => some ⟨strip342Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip342Cell4, input4.certify checked4⟩
  | _ => none

theorem covers1 : strip342Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step15.Leaves.Strip342
