module

public import Eighteen.CountPlacement.Strip280

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Eighteen.Leaves.Strip280

open Sharp.Eighteen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(35/32),
   [],
   [⟨5, (1/3), (281/840), 0, (344427479/10000000000), (1000889273/500000000), (-446875000000000000000/875778113682923569839), 3⟩],
   [⟨5, (1/3), (281/840), (1/4), (1415425461/5000000000), (1000889273/500000000), (-12500000000000000000/32436226432700872957), 3⟩],
   (-1354748354896688130749364119933658711/1083804480069284800000000000000000000)⟩

theorem checked0 : input0.check 18 strip280Cell0 strip280Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(35/32),
   [0],
   [⟨5, (1/3), (281/840), (1/4), (1415425461/5000000000), (1000889273/500000000), (-12500000000000000000/32436226432700872957), 3⟩],
   [⟨5, (1/3), (281/840), (1/2), (5439705941/10000000000), (1000889273/500000000), (-228125000000000000000/875778113682923569839), 2⟩],
   (-565435115625000/677377800043303)⟩

theorem checked1 : input1.check 18 strip280Cell1 strip280Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨6, (1/3), (281/840), (-1/2), (-311188651/625000000), (1000889273/500000000), (-228125000000000000000/875778113682923569839), 2⟩],
   [⟨6, (1/3), (281/840), 0, (39093551/10000000000), (1000889273/500000000), (-3125000000000000000/291926037894307856613), 2⟩],
   0⟩

theorem checked2 : input2.check 18 strip280Cell2 strip280Box0.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨6, (1/3), (281/840), 0, (39093551/10000000000), (1000889273/500000000), (-3125000000000000000/291926037894307856613), 2⟩],
   [⟨6, (1/3), (281/840), (1/4), (1286301143/5000000000), (1000889273/500000000), (200000000000000000000/1751556227737491045563), 2⟩],
   (2244093750/4714045207)⟩

theorem checked3 : input3.check 18 strip280Cell3 strip280Box0.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(7/8),
   [0],
   [⟨6, (1/3), (281/840), (1/4), (1286301143/5000000000), (1000889273/500000000), (200000000000000000000/1751556227737491045563), 2⟩],
   [⟨6, (1/3), (281/840), (1/2), (316892811/625000000), (1000889273/500000000), (418750000000000000000/1751556227737491045563), 3⟩],
   (4488187500/4714045207)⟩

theorem checked4 : input4.check 18 strip280Cell4 strip280Box0.domain := by decide +kernel

def input5 : CountLeafInput :=
  ⟨(45/64),
   [(3/2)],
   [⟨7, (1/3), (281/840), (-1/2), (-510583441/1250000000), (1000889273/500000000), (418750000000000000000/1751556227737491045563), 3⟩],
   [⟨7, (1/3), (281/840), 0, (179859821/1250000000), (1000889273/500000000), (856250000000000000000/1751556227737491045563), 3⟩],
   (90205591369117869/81276641500000000)⟩

theorem checked5 : input5.check 18 strip280Cell5 strip280Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip280Box0.domain 18)
  | 0 => some ⟨strip280Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip280Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip280Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip280Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip280Cell4, input4.certify checked4⟩
  | 5 => some ⟨strip280Cell5, input5.certify checked5⟩
  | _ => none

theorem covers0 : strip280Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Eighteen.Leaves.Strip280
