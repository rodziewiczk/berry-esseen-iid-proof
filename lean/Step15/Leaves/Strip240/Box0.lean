module

public import Step15.CountPlacement.Strip240

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip240

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(57/64),
   [1],
   [⟨4, (2/7), (537643778188519/1875000000000000), (-3/4), (-849059489/1250000000), (17515204847/10000000000), (-2627875563770380000000/4378801210597804939477), 3⟩],
   [⟨4, (2/7), (537643778188519/1875000000000000), (-1/2), (-4586273171/10000000000), (17515204847/10000000000), (-2002875563770380000000/4378801210597804939477), 3⟩],
   (-34526005159966182976166834744171388262500/25168462278523278168568060869131229116551)⟩

theorem checked0 : input0.check 15 strip240Cell0 strip240Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(57/64),
   [1],
   [⟨4, (2/7), (241/840), (-1/2), (-2305374011/5000000000), (17518151423/10000000000), (-56250000000000000000000/122627059938179748574903), 3⟩],
   [⟨4, (2/7), (241/840), (-3/8), (-3450128093/10000000000), (17518151423/10000000000), (-47500000000000000000000/122627059938179748574903), 3⟩],
   (-7226048756712114255213907231305365301/6267107660047287625000000000000000000)⟩

theorem checked1 : input1.check 15 strip240Cell1 strip240Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(57/64),
   [],
   [⟨4, (2/7), (241/840), (-3/8), (-3450128093/10000000000), (17518151423/10000000000), (-47500000000000000000000/122627059938179748574903), 3⟩],
   [⟨4, (2/7), (241/840), (-1/4), (-2256995851/10000000000), (17518151423/10000000000), (-38750000000000000000000/122627059938179748574903), 3⟩],
   (-48422900859375000/50136861280378301)⟩

theorem checked2 : input2.check 15 strip240Cell2 strip240Box0.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(57/64),
   [],
   [⟨4, (2/7), (241/840), (-1/4), (-2256995851/10000000000), (17518151423/10000000000), (-38750000000000000000000/122627059938179748574903), 3⟩],
   [⟨4, (2/7), (241/840), 0, (2559881/125000000), (17518151423/10000000000), (-21250000000000000000000/122627059938179748574903), 2⟩],
   (-16448454049136580175901/24682762476493932800000)⟩

theorem checked3 : input3.check 15 strip240Cell3 strip240Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip240Box0.domain 15)
  | 0 => some ⟨strip240Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip240Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip240Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip240Cell3, input3.certify checked3⟩
  | _ => none

theorem covers0 : strip240Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step15.Leaves.Strip240
