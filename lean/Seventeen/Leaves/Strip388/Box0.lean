module

public import Seventeen.CountPlacement.Strip388

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip388

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(35/32),
   [],
   [⟨7, (97/210), (389/840), 0, (30757209/5000000000), (20559296329/10000000000), (-36650000000000000000000/86349044573799528554649), 3⟩],
   [⟨7, (97/210), (389/840), (1/2), (1317321551/2500000000), (20559296329/10000000000), (-15650000000000000000000/86349044573799528554649), 2⟩],
   (-14201224193863360391975369307360923899581/25663768843441919891607500000000000000000)⟩

theorem checked0 : input0.check 17 strip388Cell0 strip388Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨8, (97/210), (389/840), (-1/2), (-1272310637/2500000000), (20559296329/10000000000), (-15650000000000000000000/86349044573799528554649), 2⟩],
   [⟨8, (97/210), (37/80), 0, 0, (2055746519/1000000000), (687500000000000000000/10278732594961042622221), 2⟩, ⟨8, (37/80), (389/840), 0, 0, (20559296329/10000000000), (6687500000000000000000/107936305738921893627177), 2⟩],
   (865721500000/3643046484347)⟩

theorem checked1 : input1.check 17 strip388Cell1 strip388Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨8, (97/210), (37/80), 0, 0, (2055746519/1000000000), (687500000000000000000/10278732594961042622221), 2⟩, ⟨8, (37/80), (389/840), 0, 0, (20559296329/10000000000), (6687500000000000000000/107936305738921893627177), 2⟩],
   [⟨8, (97/210), (389/840), (1/2), (621762037/1250000000), (20559296329/10000000000), (1062500000000000000000/3481816314158770762167), 3⟩],
   (37059379888103324367/72860929686940000000)⟩

theorem checked2 : input2.check 17 strip388Cell2 strip388Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip388Box0.domain 17)
  | 0 => some ⟨strip388Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip388Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip388Cell2, input2.certify checked2⟩
  | _ => none

theorem covers0 : strip388Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip388
