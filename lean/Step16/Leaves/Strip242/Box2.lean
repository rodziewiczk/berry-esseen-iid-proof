module

public import Step16.CountPlacement.Strip242

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip242

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input18 : CountLeafInput :=
  ⟨(3/4),
   [(5/4)],
   [⟨5, (121/420), (461352902441707/1600000000000000), (-25/32), (-7334239101/10000000000), (4529927149/2500000000), (-39477902441707/181197085920000), 2⟩],
   [⟨5, (121/420), (461352902441707/1600000000000000), (-3/4), (-1752008273/2500000000), (4529927149/2500000000), (-36352902441707/181197085920000), 2⟩],
   (-746854215710066237666818317833624430400000/1082079956896486648613294664598565214027663)⟩

theorem checked18 : input18.check 16 strip242Cell18 strip242Box2.domain := by decide +kernel

def input19 : CountLeafInput :=
  ⟨(3/4),
   [(5/4)],
   [⟨5, (121/420), (81/280), (-3/4), (-897039933/1250000000), (9068615987/5000000000), (-125000000/598870867), 2⟩],
   [⟨5, (121/420), (81/280), (-1/2), (-141856829/312500000), (9068615987/5000000000), (-2250000000/31740155951), 2⟩],
   (-1319978270315390246207497606436082913/6294985652246848878750000000000000000)⟩

theorem checked19 : input19.check 16 strip242Cell19 strip242Box2.domain := by decide +kernel

def input20 : CountLeafInput :=
  ⟨(3/4),
   [1],
   [⟨5, (121/420), (81/280), (-1/2), (-141856829/312500000), (9068615987/5000000000), (-2250000000/31740155951), 2⟩],
   [⟨5, (121/420), (81/280), (-1/4), (-1876667111/10000000000), (9068615987/5000000000), (4250000000000000000000/63480311916015870077979), 2⟩],
   (49429905000000/163845888396047)⟩

theorem checked20 : input20.check 16 strip242Cell20 strip242Box2.domain := by decide +kernel

def input21 : CountLeafInput :=
  ⟨(3/4),
   [],
   [⟨5, (121/420), (81/280), (-1/4), (-1876667111/10000000000), (9068615987/5000000000), (4250000000000000000000/63480311916015870077979), 2⟩],
   [⟨5, (121/420), (81/280), 0, (379991521/5000000000), (9068615987/5000000000), (13000000000000000000000/63480311916015870077979), 2⟩],
   (58818969545229194049/163845888396047000000)⟩

theorem checked21 : input21.check 16 strip242Cell21 strip242Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip242Box2.domain 16)
  | 18 => some ⟨strip242Cell18, input18.certify checked18⟩
  | 19 => some ⟨strip242Cell19, input19.certify checked19⟩
  | 20 => some ⟨strip242Cell20, input20.certify checked20⟩
  | 21 => some ⟨strip242Cell21, input21.certify checked21⟩
  | _ => none

theorem covers2 : strip242Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Step16.Leaves.Strip242
