module

public import Step16.CountPlacement.Strip359

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip359

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(69/64),
   [],
   [⟨6, (359/840), (3/7), 0, (20192089/5000000000), (19794866373/10000000000), (-15000000000/34641016151), 3⟩],
   [⟨6, (359/840), (3/7), (1/2), (130644341/250000000), (19794866373/10000000000), (-6250000000/34641016151), 2⟩],
   (-689761921699758758180596032249411645143/1307750462703433968421718750000000000000)⟩

theorem checked0 : input0.check 16 strip359Cell0 strip359Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(27/32),
   [],
   [⟨7, (359/840), (3/7), (-1/2), (-2549417849/5000000000), (19794866373/10000000000), (-6250000000/34641016151), 2⟩],
   [⟨7, (359/840), (719/1680), 0, 0, (2473926893/1250000000), (16000000000000000000000/207809859012051952464753), 2⟩, ⟨7, (719/1680), (3/7), 0, 0, (19794866373/10000000000), (5000000000000000000000/69282032316017320508079), 2⟩],
   (113940120000000/427120096230607)⟩

theorem checked1 : input1.check 16 strip359Cell1 strip359Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(27/32),
   [],
   [⟨7, (359/840), (719/1680), 0, 0, (2473926893/1250000000), (16000000000000000000000/207809859012051952464753), 2⟩, ⟨7, (719/1680), (3/7), 0, 0, (19794866373/10000000000), (5000000000000000000000/69282032316017320508079), 2⟩],
   [⟨7, (359/840), (3/7), (1/2), (4983669289/10000000000), (19794866373/10000000000), (7500000000000000000000/23094010772005773502693), 3⟩],
   (70584256778618218167/106780024057651750000)⟩

theorem checked2 : input2.check 16 strip359Cell2 strip359Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip359Box0.domain 16)
  | 0 => some ⟨strip359Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip359Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip359Cell2, input2.certify checked2⟩
  | _ => none

theorem covers0 : strip359Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip359
