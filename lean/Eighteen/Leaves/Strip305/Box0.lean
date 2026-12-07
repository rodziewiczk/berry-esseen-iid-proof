module

public import Eighteen.CountPlacement.Strip305

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Eighteen.Leaves.Strip305

open Sharp.Eighteen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(63/64),
   [],
   [⟨6, (61/168), (51/140), (-1/2), (-4876729663/10000000000), (20416829793/10000000000), (-18500000000000000000000/35729452135367177500089), 3⟩],
   [⟨6, (61/168), (611/1680), 0, 0, (20409690951/10000000000), (-4250000000000000000000/15874204072587756421267), 2⟩, ⟨6, (611/1680), (51/140), 0, 0, (20416829793/10000000000), (-3250000000000000000000/11909817378455725833363), 2⟩],
   (-87296748601808889158875389751473/100113547913375936000000000000000)⟩

theorem checked0 : input0.check 18 strip305Cell0 strip305Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(63/64),
   [(-1/4), (5411/4096)],
   [⟨6, (61/168), (611/1680), 0, 0, (20409690951/10000000000), (-4250000000000000000000/15874204072587756421267), 2⟩, ⟨6, (611/1680), (51/140), 0, 0, (20416829793/10000000000), (-3250000000000000000000/11909817378455725833363), 2⟩],
   [⟨6, (61/168), (51/140), (1/2), (622303143/1250000000), (20416829793/10000000000), (-1000000000000000000000/35729452135367177500089), 2⟩],
   (-92781871875000/1564274186146499)⟩

theorem checked1 : input1.check 18 strip305Cell1 strip305Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(51/64),
   [],
   [⟨7, (61/168), (51/140), (-1/2), (-1226488923/2500000000), (20416829793/10000000000), (-1000000000000000000000/35729452135367177500089), 2⟩],
   [⟨7, (61/168), (51/140), 0, (331223789/10000000000), (20416829793/10000000000), (387500000000000000000/1786472607140011010759), 3⟩],
   (8713068000000/10462606278737)⟩

theorem checked2 : input2.check 18 strip305Cell2 strip305Box0.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(51/64),
   [],
   [⟨7, (61/168), (51/140), 0, (331223789/10000000000), (20416829793/10000000000), (387500000000000000000/1786472607140011010759), 3⟩],
   [⟨7, (61/168), (51/140), (1/2), (1321983913/2500000000), (20416829793/10000000000), (75000000000000000000/162406600649091910069), 4⟩],
   (8854139829202390989/9616366065015625000)⟩

theorem checked3 : input3.check 18 strip305Cell3 strip305Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip305Box0.domain 18)
  | 0 => some ⟨strip305Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip305Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip305Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip305Cell3, input3.certify checked3⟩
  | _ => none

theorem covers0 : strip305Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Eighteen.Leaves.Strip305
