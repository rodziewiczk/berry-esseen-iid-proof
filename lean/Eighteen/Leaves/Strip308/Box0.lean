module

public import Eighteen.CountPlacement.Strip308

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Eighteen.Leaves.Strip308

open Sharp.Eighteen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨1,
   [],
   [⟨6, (11/30), (103/280), (-1/2), (-2417243219/5000000000), (10229477963/5000000000), (-19625000000000000000000/35803172862401534814987), 3⟩],
   [⟨6, (11/30), (617/1680), 0, 0, (20452018887/10000000000), (-4750000000000000000000/15907125799950633507497), 2⟩, ⟨6, (617/1680), (103/280), 0, 0, (10229477963/5000000000), (-3625000000000000000000/11934390954133844938329), 2⟩],
   (-814880227730158574036522486588902239/836536571989302970585937500000000000)⟩

theorem checked0 : input0.check 18 strip308Cell0 strip308Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨1,
   [],
   [⟨6, (11/30), (617/1680), 0, 0, (20452018887/10000000000), (-4750000000000000000000/15907125799950633507497), 2⟩, ⟨6, (617/1680), (103/280), 0, 0, (10229477963/5000000000), (-3625000000000000000000/11934390954133844938329), 2⟩],
   [⟨6, (11/30), (103/280), (1/2), (5002476697/10000000000), (10229477963/5000000000), (-2125000000000000000000/35803172862401534814987), 2⟩],
   (-3507138887625000000/21415336242926156047)⟩

theorem checked1 : input1.check 18 strip308Cell1 strip308Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(13/16),
   [],
   [⟨7, (11/30), (103/280), (-1/2), (-4959625753/10000000000), (10229477963/5000000000), (-2125000000000000000000/35803172862401534814987), 2⟩],
   [⟨7, (11/30), (103/280), 0, (245270927/10000000000), (10229477963/5000000000), (331250000000000000000/1790158643491729745311), 2⟩],
   (359055000000/503579658241)⟩

theorem checked2 : input2.check 18 strip308Cell2 strip308Box0.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(13/16),
   [],
   [⟨7, (11/30), (103/280), 0, (245270927/10000000000), (10229477963/5000000000), (331250000000000000000/1790158643491729745311), 2⟩],
   [⟨7, (11/30), (103/280), (1/2), (2605852563/5000000000), (10229477963/5000000000), (768750000000000000000/1790158643491729745311), 4⟩],
   (4537997860031142561/5035796582410000000)⟩

theorem checked3 : input3.check 18 strip308Cell3 strip308Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip308Box0.domain 18)
  | 0 => some ⟨strip308Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip308Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip308Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip308Cell3, input3.certify checked3⟩
  | _ => none

theorem covers0 : strip308Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Eighteen.Leaves.Strip308
