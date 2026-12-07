module

public import Step16.CountPlacement.Strip310

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip310

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(69/64),
   [],
   [⟨5, (31/84), (311/840), 0, (6913519/400000000), (19314734193/10000000000), (-12125000000/25350588627), 3⟩],
   [⟨5, (31/84), (311/840), (1/4), (2684210659/10000000000), (19314734193/10000000000), (-8843750000/25350588627), 2⟩],
   (-35059373267161064659100740371786284547/34243129673815123428250000000000000000)⟩

theorem checked0 : input0.check 16 strip310Cell0 strip310Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(69/64),
   [0],
   [⟨5, (31/84), (311/840), (1/4), (2684210659/10000000000), (19314734193/10000000000), (-8843750000/25350588627), 2⟩],
   [⟨5, (31/84), (311/840), (1/2), (1327854113/2500000000), (19314734193/10000000000), (-5562500000/25350588627), 2⟩],
   (-397720639890000000/619785152467242053)⟩

theorem checked1 : input1.check 16 strip310Cell1 strip310Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(27/32),
   [],
   [⟨6, (31/84), (311/840), (-1/2), (-5046831579/10000000000), (19314734193/10000000000), (-5562500000/25350588627), 2⟩],
   [⟨6, (31/84), (311/840), 0, (23614607/10000000000), (19314734193/10000000000), (16000000000000000000000/405609418116101402354529), 2⟩],
   (670236000000/3964122469687)⟩

theorem checked2 : input2.check 16 strip310Cell2 strip310Box0.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(27/32),
   [(-3/8), (4675/4096)],
   [⟨6, (31/84), (311/840), 0, (23614607/10000000000), (19314734193/10000000000), (16000000000000000000000/405609418116101402354529), 2⟩],
   [⟨6, (31/84), (311/840), (1/2), (5040645121/10000000000), (19314734193/10000000000), (121000000000000000000000/405609418116101402354529), 3⟩],
   (12989443697236876779/39641224696870000000)⟩

theorem checked3 : input3.check 16 strip310Cell3 strip310Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip310Box0.domain 16)
  | 0 => some ⟨strip310Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip310Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip310Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip310Cell3, input3.certify checked3⟩
  | _ => none

theorem covers0 : strip310Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip310
