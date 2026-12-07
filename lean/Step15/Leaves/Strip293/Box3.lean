module

public import Step15.CountPlacement.Strip293

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip293

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input36 : CountLeafInput :=
  ⟨(29/32),
   [],
   [⟨5, (293/840), (587/1680), 0, 0, (18465687407/10000000000), (-8437500000000000000000/64629905912218121625857), 2⟩, ⟨5, (587/1680), (7/20), 0, 0, (9236476601/5000000000), (-2500000000000000000000/18472953201581026495449), 2⟩],
   [⟨5, (293/840), (7/20), (1/2), (5010829007/10000000000), (9236476601/5000000000), (9765625000000000000/72159973458823357569), 2⟩],
   (377007750000000/763841295479903)⟩

theorem checked36 : input36.check 15 strip293Cell36 strip293Box3.domain := by decide +kernel

def input37 : CountLeafInput :=
  ⟨(45/64),
   [(3/2)],
   [⟨6, (293/840), (7/20), (-1/2), (-54839843/125000000), (9236476601/5000000000), (9765625000000000000/72159973458823357569), 2⟩],
   [⟨6, (293/840), (7/20), 0, (269361399/2500000000), (9236476601/5000000000), (9765625000000000000/24053324486274452523), 3⟩],
   (59607908000217386208/59675101209367421875)⟩

theorem checked37 : input37.check 15 strip293Cell37 strip293Box3.domain := by decide +kernel

def lookup3 : ℕ → Option (CertifiedRectangle strip293Box3.domain 15)
  | 36 => some ⟨strip293Cell36, input36.certify checked36⟩
  | 37 => some ⟨strip293Cell37, input37.certify checked37⟩
  | _ => none

theorem covers3 : strip293Box3.checkLeaves lookup3 := by decide +kernel

end Sharp.Step15.Leaves.Strip293
