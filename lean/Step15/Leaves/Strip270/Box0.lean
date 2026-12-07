module

public import Step15.CountPlacement.Strip270

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip270

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(17/16),
   [],
   [⟨4, (9/28), (271/840), 0, (288350141/10000000000), (18105358229/10000000000), (-58750000000000000000000/126737507597498371982457), 3⟩],
   [⟨4, (9/28), (271/840), (1/8), (94728001/625000000), (18105358229/10000000000), (-50000000000000000000000/126737507597498371982457), 3⟩],
   (-22703348431949069624502837474470157/19716909457508450781250000000000000)⟩

theorem checked0 : input0.check 15 strip270Cell0 strip270Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(67/64),
   [],
   [⟨4, (9/28), (541/1680), (1/8), (804476703/5000000000), (9048296987/5000000000), (-6171875000000000000000/15834519726258862168491), 3⟩],
   [⟨4, (9/28), (541/1680), (3/16), (279630353/1250000000), (9048296987/5000000000), (-1875000000000000000000/5278173242086287389497), 3⟩],
   (-5594062387656250000/5242160769657229387)⟩

theorem checked1 : input1.check 15 strip270Cell1 strip270Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(17/16),
   [],
   [⟨4, (541/1680), (271/840), (1/8), (161570887/1000000000), (18105358229/10000000000), (-50000000000000000000000/126737507597498371982457), 3⟩],
   [⟨4, (541/1680), (271/840), (3/16), (1121895291/5000000000), (18105358229/10000000000), (-45625000000000000000000/126737507597498371982457), 3⟩],
   (-11475538771162500000000/10640439146475401985241)⟩

theorem checked2 : input2.check 15 strip270Cell2 strip270Box0.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(51/64),
   [1],
   [⟨5, (9/28), (271/840), (-13/16), (-397212093/500000000), (18105358229/10000000000), (-45625000000000000000000/126737507597498371982457), 3⟩],
   [⟨5, (9/28), (271/840), (-3/4), (-1833843631/2500000000), (18105358229/10000000000), (-13750000000000000000000/42245835865832790660819), 2⟩],
   (-318948374375000000/328089373372940621)⟩

theorem checked3 : input3.check 15 strip270Cell3 strip270Box0.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(51/64),
   [1],
   [⟨5, (9/28), (271/840), (-3/4), (-1833843631/2500000000), (18105358229/10000000000), (-13750000000000000000000/42245835865832790660819), 2⟩],
   [⟨5, (9/28), (271/840), (-1/2), (-1209465211/2500000000), (18105358229/10000000000), (-23750000000000000000000/126737507597498371982457), 2⟩],
   (-4298302435521683664117/6907144702588223600000)⟩

theorem checked4 : input4.check 15 strip270Cell4 strip270Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip270Box0.domain 15)
  | 0 => some ⟨strip270Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip270Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip270Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip270Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip270Cell4, input4.certify checked4⟩
  | _ => none

theorem covers0 : strip270Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step15.Leaves.Strip270
