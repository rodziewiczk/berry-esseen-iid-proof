module

public import Step16.CountPlacement.Strip258

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip258

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(69/64),
   [],
   [⟨4, (43/140), (37/120), (1/8), (414864031/2500000000), (18472201337/10000000000), (-3031250000/6927075501), 3⟩],
   [⟨4, (43/140), (37/120), (3/16), (456543019/2000000000), (18472201337/10000000000), (-2796875000/6927075501), 3⟩],
   (-347610766528335637912760307993891127779/278909769539534505347500000000000000000)⟩

theorem checked0 : input0.check 16 strip258Cell0 strip258Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(53/64),
   [1],
   [⟨5, (43/140), (37/120), (-13/16), (-1570884953/2000000000), (18472201337/10000000000), (-2796875000/6927075501), 3⟩],
   [⟨5, (43/140), (37/120), (-3/4), (-1452110529/2000000000), (18472201337/10000000000), (-62500000/168953061), 3⟩],
   (-127898152703472656250/111563907815813802139)⟩

theorem checked1 : input1.check 16 strip258Cell1 strip258Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(53/64),
   [1],
   [⟨5, (43/140), (37/120), (-3/4), (-1452110529/2000000000), (18472201337/10000000000), (-62500000/168953061), 3⟩],
   [⟨5, (43/140), (37/120), (-1/2), (-4816409501/10000000000), (18472201337/10000000000), (-1625000000/6927075501), 2⟩],
   (-590538415125000000/814335093546086147)⟩

theorem checked2 : input2.check 16 strip258Cell2 strip258Box0.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(53/64),
   [],
   [⟨5, (43/140), (37/120), (-1/2), (-4816409501/10000000000), (18472201337/10000000000), (-1625000000/6927075501), 2⟩],
   [⟨5, (43/140), (37/120), 0, (52654027/2000000000), (18472201337/10000000000), (400000000000000000000/11083320804002770830201), 2⟩],
   (-103161278204474313476631/159377011165448288770000)⟩

theorem checked3 : input3.check 16 strip258Cell3 strip258Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip258Box0.domain 16)
  | 0 => some ⟨strip258Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip258Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip258Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip258Cell3, input3.certify checked3⟩
  | _ => none

theorem covers0 : strip258Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip258
