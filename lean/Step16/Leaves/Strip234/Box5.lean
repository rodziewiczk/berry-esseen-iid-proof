module

public import Step16.CountPlacement.Strip234

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip234

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input58 : CountLeafInput :=
  ⟨(23/32),
   [(3/2)],
   [⟨5, (39/140), (2236117070057887/8000000000000000), (-1/2), (-849934887/2000000000), (4487607417/2500000000), (277658598842260000000/17950429668004487607417), 2⟩],
   [⟨5, (39/140), (2236117070057887/8000000000000000), (-3/8), (-575116111/2000000000), (4487607417/2500000000), (509219532947420000000/5983476556001495869139), 2⟩],
   (32488750000/87417738291)⟩

theorem checked58 : input58.check 16 strip234Cell58 strip234Box5.domain := by decide +kernel

def input59 : CountLeafInput :=
  ⟨(23/32),
   [(3/2)],
   [⟨5, (39/140), (47/168), (-3/8), (-730928349/2500000000), (17955285859/10000000000), (6250000000000000000000/75412200612018853050153), 2⟩],
   [⟨5, (39/140), (47/168), (-5/16), (-2239328989/10000000000), (17955285859/10000000000), (8875000000000000000000/75412200612018853050153), 2⟩],
   (14861875000/29139246097)⟩

theorem checked59 : input59.check 16 strip234Cell59 strip234Box5.domain := by decide +kernel

def input60 : CountLeafInput :=
  ⟨(23/32),
   [(3/2)],
   [⟨5, (39/140), (67/240), (-5/16), (-530838643/2500000000), (17943584431/10000000000), (1656250000000000000000/13457688324003364422081), 2⟩],
   [⟨5, (39/140), (67/240), (-1/4), (-72091507/500000000), (17943584431/10000000000), (2125000000000000000000/13457688324003364422081), 2⟩],
   (56682500000/87417738291)⟩

theorem checked60 : input60.check 16 strip234Cell60 strip234Box5.domain := by decide +kernel

def input61 : CountLeafInput :=
  ⟨(23/32),
   [(3/2)],
   [⟨5, (67/240), (47/168), (-5/16), (-26813009/125000000), (17955285859/10000000000), (8875000000000000000000/75412200612018853050153), 2⟩],
   [⟨5, (67/240), (47/168), (-1/4), (-732269297/5000000000), (17955285859/10000000000), (11500000000000000000000/75412200612018853050153), 2⟩],
   (32554320000000/51996021776237)⟩

theorem checked61 : input61.check 16 strip234Cell61 strip234Box5.domain := by decide +kernel

def input62 : CountLeafInput :=
  ⟨(23/32),
   [],
   [⟨5, (39/140), (47/168), (-1/4), (-778871079/5000000000), (17955285859/10000000000), (11500000000000000000000/75412200612018853050153), 2⟩],
   [⟨5, (39/140), (47/168), 0, (560544727/5000000000), (17955285859/10000000000), (22000000000000000000000/75412200612018853050153), 3⟩],
   (105070000000/87417738291)⟩

theorem checked62 : input62.check 16 strip234Cell62 strip234Box5.domain := by decide +kernel

def input63 : CountLeafInput :=
  ⟨(23/32),
   [],
   [⟨5, (39/140), (47/168), 0, (560544727/5000000000), (17955285859/10000000000), (22000000000000000000000/75412200612018853050153), 3⟩],
   [⟨5, (39/140), (47/168), (1/2), (6107096333/10000000000), (17955285859/10000000000), (43000000000000000000000/75412200612018853050153), 4⟩],
   (671597228156869021/437088691455000000)⟩

theorem checked63 : input63.check 16 strip234Cell63 strip234Box5.domain := by decide +kernel

def lookup5 : ℕ → Option (CertifiedRectangle strip234Box5.domain 16)
  | 58 => some ⟨strip234Cell58, input58.certify checked58⟩
  | 59 => some ⟨strip234Cell59, input59.certify checked59⟩
  | 60 => some ⟨strip234Cell60, input60.certify checked60⟩
  | 61 => some ⟨strip234Cell61, input61.certify checked61⟩
  | 62 => some ⟨strip234Cell62, input62.certify checked62⟩
  | 63 => some ⟨strip234Cell63, input63.certify checked63⟩
  | _ => none

theorem covers5 : strip234Box5.checkLeaves lookup5 := by decide +kernel

end Sharp.Step16.Leaves.Strip234
