module

public import Seventeen.CountPlacement.Strip243

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip243

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(69/64),
   [],
   [⟨4, (81/280), (61/210), (1/8), (866385601/5000000000), (18718162691/10000000000), (-170750000000000000000000/393081416442235691290659), 3⟩],
   [⟨4, (81/280), (61/210), (3/16), (2353217973/10000000000), (18718162691/10000000000), (-157625000000000000000000/393081416442235691290659), 3⟩],
   (-23325552528752492235697341402596935817/17533650701740383387656250000000000000)⟩

theorem checked0 : input0.check 17 strip243Cell0 strip243Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(53/64),
   [1],
   [⟨5, (81/280), (61/210), (-13/16), (-7776398971/10000000000), (18718162691/10000000000), (-157625000000000000000000/393081416442235691290659), 3⟩],
   [⟨5, (81/280), (61/210), (-3/4), (-718222501/1000000000), (18718162691/10000000000), (-8500000000000000000000/23122436261307981840627), 3⟩],
   (-1233423332761210937500/1009938280420246083129)⟩

theorem checked1 : input1.check 17 strip243Cell1 strip243Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(53/64),
   [1],
   [⟨5, (81/280), (61/210), (-3/4), (-718222501/1000000000), (18718162691/10000000000), (-8500000000000000000000/23122436261307981840627), 3⟩],
   [⟨5, (81/280), (61/210), (-1/2), (-2369070147/5000000000), (18718162691/10000000000), (-92000000000000000000000/393081416442235691290659), 2⟩],
   (-86945654733437500000/112215364491138453681)⟩

theorem checked2 : input2.check 17 strip243Cell2 strip243Box0.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(53/64),
   [],
   [⟨5, (81/280), (61/210), (-1/2), (-2369070147/5000000000), (18718162691/10000000000), (-92000000000000000000000/393081416442235691290659), 2⟩],
   [⟨5, (81/280), (61/210), 0, (338888563/10000000000), (18718162691/10000000000), (812500000000000000000/24567588533057265354729), 2⟩],
   (-54008398522917714042604591/80795062433619686650320000)⟩

theorem checked3 : input3.check 17 strip243Cell3 strip243Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip243Box0.domain 17)
  | 0 => some ⟨strip243Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip243Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip243Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip243Cell3, input3.certify checked3⟩
  | _ => none

theorem covers0 : strip243Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip243
