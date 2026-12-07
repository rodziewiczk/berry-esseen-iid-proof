module

public import Step16.CountPlacement.Strip258

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip258

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input4 : CountLeafInput :=
  ⟨(53/64),
   [(5/4)],
   [⟨5, (43/140), (37/120), (-1/2), (-4816409501/10000000000), (18472201337/10000000000), (-1625000000/6927075501), 2⟩],
   [⟨5, (43/140), (37/120), (-1/4), (-143346589/625000000), (18472201337/10000000000), (-687500000/6927075501), 2⟩],
   (-1350793423663795957971847414748087474091/4523346136106392844690000000000000000000)⟩

theorem checked4 : input4.check 16 strip258Cell4 strip258Box1.domain := by decide +kernel

def input5 : CountLeafInput :=
  ⟨(53/64),
   [],
   [⟨5, (43/140), (37/120), (-1/4), (-143346589/625000000), (18472201337/10000000000), (-687500000/6927075501), 2⟩],
   [⟨5, (43/140), (37/120), 0, (52654027/2000000000), (18472201337/10000000000), (400000000000000000000/11083320804002770830201), 2⟩],
   (3351180000000/19241204216887)⟩

theorem checked5 : input5.check 16 strip258Cell5 strip258Box1.domain := by decide +kernel

def input6 : CountLeafInput :=
  ⟨(53/64),
   [],
   [⟨5, (43/140), (37/120), 0, (52654027/2000000000), (18472201337/10000000000), (400000000000000000000/11083320804002770830201), 2⟩],
   [⟨5, (43/140), (37/120), (1/8), (1539435357/10000000000), (18472201337/10000000000), (1150000000000000000000/11083320804002770830201), 2⟩],
   (67747381245249457031/192412042168870000000)⟩

theorem checked6 : input6.check 16 strip258Cell6 strip258Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip258Box1.domain 16)
  | 4 => some ⟨strip258Cell4, input4.certify checked4⟩
  | 5 => some ⟨strip258Cell5, input5.certify checked5⟩
  | 6 => some ⟨strip258Cell6, input6.certify checked6⟩
  | _ => none

theorem covers1 : strip258Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step16.Leaves.Strip258
