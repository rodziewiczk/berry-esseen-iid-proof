module

public import Eighteen.CountPlacement.Strip289

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Eighteen.Leaves.Strip289

open Sharp.Eighteen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(37/32),
   [0, (13973/8192)],
   [⟨5, (289/840), (29/84), 0, (572315443/10000000000), (5042864731/2500000000), (-85000000000000000000000/141200212442387452466679), 3⟩],
   [⟨5, (289/840), (29/84), (1/2), (284662581/500000000), (5042864731/2500000000), (-50000000000000000000000/141200212442387452466679), 3⟩],
   (-45223217814776901626500039288566444145707/39493648891975217850962500000000000000000)⟩

theorem checked0 : input0.check 18 strip289Cell0 strip289Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(29/32),
   [],
   [⟨6, (289/840), (29/84), (-1/2), (-2497769091/5000000000), (5042864731/2500000000), (-50000000000000000000000/141200212442387452466679), 3⟩],
   [⟨6, (289/840), (193/560), 0, 0, (2016322109/1000000000), (-4750000000000000000000/47047515869065278388857), 2⟩, ⟨6, (193/560), (29/84), 0, 0, (5042864731/2500000000), (-5000000000000000000000/47066737480795817488893), 2⟩],
   (-1012731287286600000000/3159491911358017428077)⟩

theorem checked1 : input1.check 18 strip289Cell1 strip289Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(29/32),
   [],
   [⟨6, (289/840), (193/560), 0, 0, (2016322109/1000000000), (-4750000000000000000000/47047515869065278388857), 2⟩, ⟨6, (193/560), (29/84), 0, 0, (5042864731/2500000000), (-5000000000000000000000/47066737480795817488893), 2⟩],
   [⟨6, (289/840), (29/84), (1/4), (490791761/2000000000), (5042864731/2500000000), (976562500000000000/55156332996921569721), 2⟩],
   (80428320000000/756475516060301)⟩

theorem checked2 : input2.check 18 strip289Cell2 strip289Box0.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(29/32),
   [0],
   [⟨6, (289/840), (29/84), (1/4), (490791761/2000000000), (5042864731/2500000000), (976562500000000000/55156332996921569721), 2⟩],
   [⟨6, (289/840), (29/84), (1/2), (62189503/125000000), (5042864731/2500000000), (7812500000000000000/55156332996921569721), 2⟩],
   (432302220000000/756475516060301)⟩

theorem checked3 : input3.check 18 strip289Cell3 strip289Box0.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(47/64),
   [(3/2)],
   [⟨7, (289/840), (29/84), (-1/2), (-1116696003/2500000000), (5042864731/2500000000), (7812500000000000000/55156332996921569721), 2⟩],
   [⟨7, (289/840), (29/84), 0, (950651189/10000000000), (5042864731/2500000000), (1953125000000000000/5014212090629233611), 3⟩],
   (488722059311376937347/472797197537688125000)⟩

theorem checked4 : input4.check 18 strip289Cell4 strip289Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip289Box0.domain 18)
  | 0 => some ⟨strip289Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip289Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip289Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip289Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip289Cell4, input4.certify checked4⟩
  | _ => none

theorem covers0 : strip289Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Eighteen.Leaves.Strip289
