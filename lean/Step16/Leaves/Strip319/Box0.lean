module

public import Step16.CountPlacement.Strip319

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip319

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(73/64),
   [0],
   [⟨5, (319/840), (8/21), (1/4), (574320523/2000000000), (19424836243/10000000000), (-2218750000/5099019513), 3⟩],
   [⟨5, (319/840), (8/21), (1/2), (2764322723/5000000000), (19424836243/10000000000), (-1562500000/5099019513), 2⟩],
   (-1554971439792334342656897357809138241/1766239164693063744050000000000000000)⟩

theorem checked0 : input0.check 16 strip319Cell0 strip319Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(57/64),
   [],
   [⟨6, (319/840), (8/21), (-1/2), (-25384961/50000000), (19424836243/10000000000), (-1562500000/5099019513), 2⟩],
   [⟨6, (319/840), (213/560), 0, 0, (19418983979/10000000000), (-750000000/16991610979), 2⟩, ⟨6, (213/560), (8/21), 0, 0, (19424836243/10000000000), (-250000000/5099019513), 2⟩],
   (-5661529243776000000000/47017286564129356866611)⟩

theorem checked1 : input1.check 16 strip319Cell1 strip319Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(57/64),
   [],
   [⟨6, (319/840), (213/560), 0, 0, (19418983979/10000000000), (-750000000/16991610979), 2⟩, ⟨6, (213/560), (8/21), 0, 0, (19424836243/10000000000), (-250000000/5099019513), 2⟩],
   [⟨6, (319/840), (8/21), (1/4), (2441249277/10000000000), (19424836243/10000000000), (32500000000000000000000/407921561124101980390281), 2⟩],
   (244636140000000/806609482804213)⟩

theorem checked2 : input2.check 16 strip319Cell2 strip319Box0.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(57/64),
   [0],
   [⟨6, (319/840), (8/21), (1/4), (2441249277/10000000000), (19424836243/10000000000), (32500000000000000000000/407921561124101980390281), 2⟩],
   [⟨6, (319/840), (8/21), (1/2), (4950350947/10000000000), (19424836243/10000000000), (85000000000000000000000/407921561124101980390281), 2⟩],
   (596510040000000/806609482804213)⟩

theorem checked3 : input3.check 16 strip319Cell3 strip319Box0.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(45/64),
   [(3/2)],
   [⟨7, (319/840), (8/21), (-1/2), (-868092169/2000000000), (19424836243/10000000000), (85000000000000000000000/407921561124101980390281), 2⟩],
   [⟨7, (319/840), (8/21), 0, (28036243/250000000), (19424836243/10000000000), (190000000000000000000000/407921561124101980390281), 3⟩],
   (23459717175769279251/22915042125119687500)⟩

theorem checked4 : input4.check 16 strip319Cell4 strip319Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip319Box0.domain 16)
  | 0 => some ⟨strip319Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip319Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip319Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip319Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip319Cell4, input4.certify checked4⟩
  | _ => none

theorem covers0 : strip319Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip319
