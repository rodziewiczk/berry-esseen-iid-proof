module

public import Step15.CountPlacement.Strip365

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip365

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨1,
   [],
   [⟨6, (73/168), (487/1120), 0, 0, (9599838941/5000000000), (-4570312500000000000000/16799718144594482652611), 2⟩, ⟨6, (487/1120), (731/1680), 0, 0, (9600594943/5000000000), (-3687500000000000000000/13440832919142260886359), 2⟩, ⟨6, (731/1680), (209/480), 0, 0, (19202694853/10000000000), (-531250000000000000000/1920269484835761323943), 2⟩, ⟨6, (209/480), (61/140), 0, 0, (9602096391/5000000000), (-18750000000000000000000/67214674726109839752523), 2⟩],
   [⟨6, (73/168), (61/140), (1/2), (502294913/1000000000), (9602096391/5000000000), (-1250000000000000000000/67214674726109839752523), 2⟩],
   (-702172450898262768986279810102480211/25355444223195468910000000000000000000)⟩

theorem checked0 : input0.check 15 strip365Cell0 strip365Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(25/32),
   [(3/2)],
   [⟨7, (73/168), (61/140), (-1/2), (-1228972157/2500000000), (9602096391/5000000000), (-1250000000000000000000/67214674726109839752523), 2⟩],
   [⟨7, (73/168), (61/140), 0, (157359853/5000000000), (9602096391/5000000000), (203125000000000000000/840183434246032952733), 3⟩],
   (2441804973748176729/7161750366200000000)⟩

theorem checked1 : input1.check 15 strip365Cell1 strip365Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip365Box0.domain 15)
  | 0 => some ⟨strip365Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip365Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip365Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step15.Leaves.Strip365
