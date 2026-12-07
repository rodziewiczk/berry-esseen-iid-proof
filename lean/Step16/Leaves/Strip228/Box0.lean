module

public import Step16.CountPlacement.Strip228

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip228

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(29/32),
   [1],
   [⟨4, (19/70), (229/840), (-1/2), (-4503935127/10000000000), (8906130529/5000000000), (-2828125000/5844648159), 3⟩],
   [⟨4, (19/70), (229/840), (-3/8), (-209760541/625000000), (8906130529/5000000000), (-2417968750/5844648159), 3⟩],
   (-49453282361135415301679465061527754243/37874844929193424620800000000000000000)⟩

theorem checked0 : input0.check 16 strip228Cell0 strip228Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(29/32),
   [(5/4)],
   [⟨4, (19/70), (229/840), (-3/8), (-209760541/625000000), (8906130529/5000000000), (-2417968750/5844648159), 3⟩],
   [⟨4, (19/70), (229/840), (-5/16), (-69232771/250000000), (8906130529/5000000000), (-2212890625/5844648159), 3⟩],
   (-136182881465763671875/112440945883542979343)⟩

theorem checked1 : input1.check 16 strip228Cell1 strip228Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(29/32),
   [],
   [⟨4, (19/70), (229/840), (-5/16), (-69232771/250000000), (8906130529/5000000000), (-2212890625/5844648159), 3⟩],
   [⟨4, (19/70), (229/840), (-1/4), (-135912837/625000000), (8906130529/5000000000), (-2007812500/5844648159), 3⟩],
   (-125073792782052734375/112440945883542979343)⟩

theorem checked2 : input2.check 16 strip228Cell2 strip228Box0.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(29/32),
   [],
   [⟨4, (19/70), (229/840), (-1/4), (-135912837/625000000), (8906130529/5000000000), (-2007812500/5844648159), 3⟩],
   [⟨4, (19/70), (229/840), 0, (269021641/10000000000), (8906130529/5000000000), (-62500000/307613061), 2⟩],
   (-1607965252004489016252453/2367177808074589038800000)⟩

theorem checked3 : input3.check 16 strip228Cell3 strip228Box0.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(29/32),
   [],
   [⟨4, (1089287303201113/4000000000000000), (229/840), 0, (208389199/5000000000), (8906130529/5000000000), (-62500000/307613061), 2⟩],
   [⟨4, (1089287303201113/4000000000000000), (229/840), (1/16), (208072007/2000000000), (8906130529/5000000000), (-982421875/5844648159), 2⟩],
   (-233807052311950688128866843716460841924441852651/330664693677285482845687444135010539063248565625)⟩

theorem checked4 : input4.check 16 strip228Cell4 strip228Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip228Box0.domain 16)
  | 0 => some ⟨strip228Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip228Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip228Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip228Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip228Cell4, input4.certify checked4⟩
  | _ => none

theorem covers0 : strip228Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip228
