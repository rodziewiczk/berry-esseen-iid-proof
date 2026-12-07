module

public import Seventeen.CountPlacement.Strip240

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip240

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(67/64),
   [],
   [⟨4, (2/7), (241/840), 0, (728671/15625000), (745979853/400000000), (-16750000000000000000000/35603583886905220899489), 3⟩],
   [⟨4, (2/7), (241/840), (1/8), (210313037/1250000000), (745979853/400000000), (-158000000000000000000000/391639422755957429894379), 3⟩],
   (-20856000469319890543522416187582586433/15516056285316633312500000000000000000)⟩

theorem checked0 : input0.check 17 strip240Cell0 strip240Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(67/64),
   [],
   [⟨4, (2/7), (241/840), (1/8), (210313037/1250000000), (745979853/400000000), (-158000000000000000000000/391639422755957429894379), 3⟩],
   [⟨4, (2/7), (241/840), (3/16), (2303370347/10000000000), (745979853/400000000), (-7625000000000000000000/20612601197681969994441), 3⟩],
   (-306568559718750000/248256900565066133)⟩

theorem checked1 : input1.check 17 strip240Cell1 strip240Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(13/16),
   [1],
   [⟨5, (2/7), (241/840), (-13/16), (-7785220821/10000000000), (745979853/400000000), (-7625000000000000000000/20612601197681969994441), 3⟩],
   [⟨5, (2/7), (241/840), (-3/4), (-3590393987/5000000000), (745979853/400000000), (-131750000000000000000000/391639422755957429894379), 2⟩],
   (-1127548619928828125/993027602260264532)⟩

theorem checked2 : input2.check 17 strip240Cell2 strip240Box0.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(13/16),
   [1],
   [⟨5, (2/7), (241/840), (-3/4), (-3590393987/5000000000), (745979853/400000000), (-131750000000000000000000/391639422755957429894379), 2⟩],
   [⟨5, (2/7), (241/840), (-1/2), (-4700795583/10000000000), (745979853/400000000), (-79250000000000000000000/391639422755957429894379), 2⟩],
   (-167928271213281250/248256900565066133)⟩

theorem checked3 : input3.check 17 strip240Cell3 strip240Box0.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(13/16),
   [],
   [⟨5, (2/7), (241/840), (-1/2), (-4700795583/10000000000), (745979853/400000000), (-79250000000000000000000/391639422755957429894379), 2⟩],
   [⟨5, (2/7), (241/840), 0, (83689387/2000000000), (745979853/400000000), (804687500000000000000/12238731963832426079517), 2⟩],
   (-33713127770707091096220131/49651380113013226600000000)⟩

theorem checked4 : input4.check 17 strip240Cell4 strip240Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip240Box0.domain 17)
  | 0 => some ⟨strip240Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip240Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip240Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip240Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip240Cell4, input4.certify checked4⟩
  | _ => none

theorem covers0 : strip240Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip240
