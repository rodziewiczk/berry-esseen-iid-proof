module

public import Step16.CountPlacement.Strip306

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip306

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(17/16),
   [],
   [⟨5, (51/140), (307/840), 0, (21805887/2000000000), (9631268757/5000000000), (-22250000000/50564160969), 3⟩],
   [⟨5, (51/140), (307/840), (1/8), (26990413/200000000), (9631268757/5000000000), (-18968750000/50564160969), 3⟩],
   (-6878776339477898561428930328171127807429/6289763119300913615050000000000000000000)⟩

theorem checked0 : input0.check 16 strip306Cell0 strip306Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(17/16),
   [(-1/4), (5273/4096)],
   [⟨5, (51/140), (307/840), (1/8), (26990413/200000000), (9631268757/5000000000), (-18968750000/50564160969), 3⟩],
   [⟨5, (51/140), (307/840), (1/4), (1310285071/5000000000), (9631268757/5000000000), (-15687500000/50564160969), 2⟩],
   (-114524520011606250000/125795262386018272301)⟩

theorem checked1 : input1.check 16 strip306Cell1 strip306Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(17/16),
   [0],
   [⟨5, (51/140), (307/840), (1/4), (1310285071/5000000000), (9631268757/5000000000), (-15687500000/50564160969), 2⟩],
   [⟨5, (51/140), (307/840), (1/2), (654394531/1250000000), (9631268757/5000000000), (-9125000000/50564160969), 2⟩],
   (-66596779947950000000/125795262386018272301)⟩

theorem checked2 : input2.check 16 strip306Cell2 strip306Box0.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(53/64),
   [],
   [⟨6, (51/140), (307/840), (-1/2), (-627100393/1250000000), (9631268757/5000000000), (-9125000000/50564160969), 2⟩],
   [⟨6, (51/140), (307/840), 0, (95196247/10000000000), (9631268757/5000000000), (32000000000000000000000/404513287836101128321959), 2⟩],
   (558530000000/1820249801529)⟩

theorem checked3 : input3.check 16 strip306Cell3 strip306Box0.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(53/64),
   [],
   [⟨6, (51/140), (307/840), 0, (95196247/10000000000), (9631268757/5000000000), (32000000000000000000000/404513287836101128321959), 2⟩],
   [⟨6, (51/140), (307/840), (1/4), (2631361583/10000000000), (9631268757/5000000000), (84500000000000000000000/404513287836101128321959), 3⟩],
   (35784874121823028531/109214988091740000000)⟩

theorem checked4 : input4.check 16 strip306Cell4 strip306Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip306Box0.domain 16)
  | 0 => some ⟨strip306Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip306Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip306Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip306Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip306Cell4, input4.certify checked4⟩
  | _ => none

theorem covers0 : strip306Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip306
