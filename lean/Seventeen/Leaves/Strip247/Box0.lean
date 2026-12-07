module

public import Seventeen.CountPlacement.Strip247

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip247

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(35/32),
   [],
   [⟨4, (247/840), (5011345380959997/17000000000000000), 0, (339368729/5000000000), (18799137801/10000000000), (-2528363452399992500000/4699784449517716178103), 3⟩],
   [⟨4, (247/840), (5011345380959997/17000000000000000), (1/4), (393001009/1250000000), (18799137801/10000000000), (-1903363452399992500000/4699784449517716178103), 3⟩],
   (-18634686339067444417202056176524348084630000/13767279995164168445353067541695383919805429)⟩

theorem checked0 : input0.check 17 strip247Cell0 strip247Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(35/32),
   [0],
   [⟨4, (247/840), (31/105), (1/4), (3062153393/10000000000), (3761506911/2000000000), (-2125000000000000000000/5196818757832220079561), 3⟩],
   [⟨4, (247/840), (31/105), (1/2), (5658986993/10000000000), (3761506911/2000000000), (-27250000000000000000000/98739556398812181511659), 3⟩],
   (-501422237602801861036343512402475830791243/556830374312241537038960000000000000000000)⟩

theorem checked1 : input1.check 17 strip247Cell1 strip247Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(27/32),
   [],
   [⟨5, (247/840), (31/105), (-1/2), (-2387400707/5000000000), (3761506911/2000000000), (-27250000000000000000000/98739556398812181511659), 2⟩],
   [⟨5, (247/840), (31/105), 0, (247823091/10000000000), (3761506911/2000000000), (-1000000000000000000000/98739556398812181511659), 2⟩],
   (-730736704815913674801012447/1113660748624483074077920000)⟩

theorem checked2 : input2.check 17 strip247Cell2 strip247Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip247Box0.domain 17)
  | 0 => some ⟨strip247Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip247Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip247Cell2, input2.certify checked2⟩
  | _ => none

theorem covers0 : strip247Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip247
