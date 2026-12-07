module

public import Step16.CountPlacement.Strip348

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip348

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(65/64),
   [],
   [⟨6, (29/70), (199/480), 0, 0, (3941199761/2000000000), (-4750000000/14779499103), 2⟩, ⟨6, (199/480), (697/1680), 0, 0, (9854029587/5000000000), (-33500000000/103467310653), 2⟩, ⟨6, (697/1680), (349/840), 0, 0, (19250154/9765625), (-34000000000/103488827883), 2⟩],
   [⟨6, (29/70), (349/840), (1/2), (5041658801/10000000000), (19250154/9765625), (-7750000000/103488827883), 2⟩],
   (-1377395441559796949707443516132105601593/6859501146668538799580000000000000000000)⟩

theorem checked0 : input0.check 16 strip348Cell0 strip348Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(13/16),
   [],
   [⟨7, (29/70), (349/840), (-1/2), (-501049629/1000000000), (19250154/9765625), (-7750000000/103488827883), 2⟩],
   [⟨7, (29/70), (349/840), 0, (10852459/625000000), (19250154/9765625), (144531250000000000000/808506468000202126617), 2⟩],
   (3630445000000/5856993498073)⟩

theorem checked1 : input1.check 16 strip348Cell1 strip348Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(13/16),
   [],
   [⟨7, (29/70), (349/840), 0, (10852459/625000000), (19250154/9765625), (144531250000000000000/808506468000202126617), 2⟩],
   [⟨7, (29/70), (349/840), (1/2), (2560333683/5000000000), (19250154/9765625), (349609375000000000000/808506468000202126617), 3⟩],
   (84348783770850474267/117139869961460000000)⟩

theorem checked2 : input2.check 16 strip348Cell2 strip348Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip348Box0.domain 16)
  | 0 => some ⟨strip348Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip348Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip348Cell2, input2.certify checked2⟩
  | _ => none

theorem covers0 : strip348Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip348
