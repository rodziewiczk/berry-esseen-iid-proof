module

public import Seventeen.CountPlacement.Strip244

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip244

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(69/64),
   [],
   [⟨4, (61/210), (309721046182057/1062500000000000), (1/8), (356045299/2000000000), (9368814053/5000000000), (-1038170923641140000000/2342203513050133453281), 3⟩],
   [⟨4, (61/210), (309721046182057/1062500000000000), (3/16), (2401034209/10000000000), (9368814053/5000000000), (-320015307880380000000/780734504350044484427), 3⟩],
   (-403622934780396013996383029402074435984375/296003166514782336194761402535848256620378)⟩

theorem checked0 : input0.check 17 strip244Cell0 strip244Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(53/64),
   [1],
   [⟨5, (61/210), (7/24), (-13/16), (-155436649/200000000), (9370369227/5000000000), (-11562500000000000000000/28111107677387796483807), 3⟩],
   [⟨5, (61/210), (7/24), (-3/4), (-1436200871/2000000000), (9370369227/5000000000), (-10625000000000000000000/28111107677387796483807), 3⟩],
   (-348248812879516941497275762085215691/278723738471410512109375000000000000)⟩

theorem checked1 : input1.check 17 strip244Cell1 strip244Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(53/64),
   [1],
   [⟨5, (61/210), (7/24), (-3/4), (-1436200871/2000000000), (9370369227/5000000000), (-10625000000000000000000/28111107677387796483807), 3⟩],
   [⟨5, (61/210), (7/24), (-1/2), (-4748646581/10000000000), (9370369227/5000000000), (-625000000000000000000/2555555243398890589437), 2⟩],
   (-44261962450000000/54887136191293147)⟩

theorem checked2 : input2.check 17 strip244Cell2 strip244Box0.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(53/64),
   [],
   [⟨5, (61/210), (7/24), (-1/2), (-4748646581/10000000000), (9370369227/5000000000), (-625000000000000000000/2555555243398890589437), 2⟩],
   [⟨5, (61/210), (7/24), 0, (314546317/10000000000), (9370369227/5000000000), (125000000000000000000/5622221536715854573461), 2⟩],
   (-542640290584427222355867/815466023413498184000000)⟩

theorem checked3 : input3.check 17 strip244Cell3 strip244Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip244Box0.domain 17)
  | 0 => some ⟨strip244Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip244Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip244Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip244Cell3, input3.certify checked3⟩
  | _ => none

theorem covers0 : strip244Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip244
