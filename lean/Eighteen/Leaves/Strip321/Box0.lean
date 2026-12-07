module

public import Eighteen.CountPlacement.Strip321

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Eighteen.Leaves.Strip321

open Sharp.Eighteen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(69/64),
   [],
   [⟨6, (107/280), (23/60), 0, (59575509/10000000000), (4125530269/2000000000), (-62500000000000000000/143247578765057896373), 3⟩],
   [⟨6, (107/280), (23/60), (1/2), (2595446977/5000000000), (4125530269/2000000000), (-250000000000000000000/1289228208885521067357), 2⟩],
   (-2186449577867500963046657304768412227/3595609734715329190234375000000000000)⟩

theorem checked0 : input0.check 18 strip321Cell0 strip321Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(55/64),
   [],
   [⟨7, (107/280), (23/60), (-1/2), (-1276056741/2500000000), (4125530269/2000000000), (-250000000000000000000/1289228208885521067357), 2⟩],
   [⟨7, (107/280), (643/1680), 0, 0, (4124315033/2000000000), (2421875000000000000/45109695679881017031), 2⟩, ⟨7, (643/1680), (23/60), 0, 0, (4125530269/2000000000), (12500000000000000000/257845641830197996861), 2⟩],
   (3798004000000/17989404427889)⟩

theorem checked1 : input1.check 18 strip321Cell1 strip321Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(55/64),
   [],
   [⟨7, (107/280), (643/1680), 0, 0, (4124315033/2000000000), (2421875000000000000/45109695679881017031), 2⟩, ⟨7, (643/1680), (23/60), 0, 0, (4125530269/2000000000), (12500000000000000000/257845641830197996861), 2⟩],
   [⟨7, (107/280), (23/60), (1/2), (4976695979/10000000000), (4125530269/2000000000), (75000000000000000000/257845641830197996861), 3⟩],
   (928222598216056521/1124337776743062500)⟩

theorem checked2 : input2.check 18 strip321Cell2 strip321Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip321Box0.domain 18)
  | 0 => some ⟨strip321Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip321Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip321Cell2, input2.certify checked2⟩
  | _ => none

theorem covers0 : strip321Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Eighteen.Leaves.Strip321
