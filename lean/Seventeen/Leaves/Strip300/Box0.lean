module

public import Seventeen.CountPlacement.Strip300

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip300

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(9/8),
   [0],
   [⟨5, (5/14), (43/120), (1/4), (2876987417/10000000000), (3954146909/2000000000), (-1262500000000000000000/2965610181564606570423), 3⟩],
   [⟨5, (5/14), (43/120), (1/2), (275638461/500000000), (3954146909/2000000000), (-887500000000000000000/2965610181564606570423), 2⟩],
   (-36937872353119639213312100067400551/40278876906593089843750000000000000)⟩

theorem checked0 : input0.check 17 strip300Cell0 strip300Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(57/64),
   [],
   [⟨6, (5/14), (43/120), (-1/2), (-1008127399/2000000000), (3954146909/2000000000), (-887500000000000000000/2965610181564606570423), 2⟩],
   [⟨6, (5/14), (601/1680), 0, 0, (19763467201/10000000000), (-1712500000000000000000/41503281117940713823059), 2⟩, ⟨6, (601/1680), (43/120), 0, 0, (3954146909/2000000000), (-12500000000000000000/269600925596782415493), 2⟩],
   (-10931352862187500/92802532392790479)⟩

theorem checked1 : input1.check 17 strip300Cell1 strip300Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(57/64),
   [],
   [⟨6, (5/14), (601/1680), 0, 0, (19763467201/10000000000), (-1712500000000000000000/41503281117940713823059), 2⟩, ⟨6, (601/1680), (43/120), 0, 0, (3954146909/2000000000), (-12500000000000000000/269600925596782415493), 2⟩],
   [⟨6, (5/14), (43/120), (1/4), (2475689647/10000000000), (3954146909/2000000000), (2375000000000000000000/29656101821837916803847), 2⟩],
   (13963250000/43124168133)⟩

theorem checked2 : input2.check 17 strip300Cell2 strip300Box0.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(57/64),
   [0],
   [⟨6, (5/14), (43/120), (1/4), (2475689647/10000000000), (3954146909/2000000000), (2375000000000000000000/29656101821837916803847), 2⟩],
   [⟨6, (5/14), (43/120), (1/2), (4982912503/10000000000), (3954146909/2000000000), (875000000000000000000/4236585974548273829121), 2⟩],
   (11170600000/14374722711)⟩

theorem checked3 : input3.check 17 strip300Cell3 strip300Box0.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(45/64),
   [(3/2)],
   [⟨7, (5/14), (43/120), (-1/2), (-4292300223/10000000000), (3954146909/2000000000), (875000000000000000000/4236585974548273829121), 3⟩],
   [⟨7, (5/14), (43/120), 0, (1182792979/10000000000), (3954146909/2000000000), (13625000000000000000000/29656101821837916803847), 3⟩],
   (3690936918781021/3659552625000000)⟩

theorem checked4 : input4.check 17 strip300Cell4 strip300Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip300Box0.domain 17)
  | 0 => some ⟨strip300Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip300Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip300Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip300Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip300Cell4, input4.certify checked4⟩
  | _ => none

theorem covers0 : strip300Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip300
