module

public import Eighteen.CountPlacement.Strip364

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Eighteen.Leaves.Strip364

open Sharp.Eighteen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(17/16),
   [],
   [⟨7, (13/30), (243/560), 0, 0, (21027178113/10000000000), (-5675000000000000000000/14719024676208702448053), 2⟩, ⟨7, (243/560), (73/168), 0, 0, (4206105863/2000000000), (-898437500000000000000/2300214143429055066087), 2⟩],
   [⟨7, (13/30), (73/168), (1/2), (160272291/312500000), (4206105863/2000000000), (-39062500000000000000/255579349269895007343), 2⟩],
   (-3949238665970783714245632727020111/8366117994028768187500000000000000)⟩

theorem checked0 : input0.check 18 strip364Cell0 strip364Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(55/64),
   [],
   [⟨8, (13/30), (73/168), (-1/2), (-1024468517/2000000000), (4206105863/2000000000), (-39062500000000000000/255579349269895007343), 2⟩],
   [⟨8, (13/30), (243/560), 0, 0, (21027178113/10000000000), (165625000000000000000/1839878084897752529553), 2⟩, ⟨8, (243/560), (73/168), 0, 0, (4206105863/2000000000), (156250000000000000000/1840171315114908845531), 2⟩],
   (359055000000/1095133731029)⟩

theorem checked1 : input1.check 18 strip364Cell1 strip364Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(55/64),
   [],
   [⟨8, (13/30), (243/560), 0, 0, (21027178113/10000000000), (165625000000000000000/1839878084897752529553), 2⟩, ⟨8, (243/560), (73/168), 0, 0, (4206105863/2000000000), (156250000000000000000/1840171315114908845531), 2⟩],
   [⟨8, (13/30), (73/168), (1/2), (4954875983/10000000000), (4206105863/2000000000), (593750000000000000000/1840171315114908845531), 3⟩],
   (1338068387377430181/2190267462058000000)⟩

theorem checked2 : input2.check 18 strip364Cell2 strip364Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip364Box0.domain 18)
  | 0 => some ⟨strip364Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip364Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip364Cell2, input2.certify checked2⟩
  | _ => none

theorem covers0 : strip364Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Eighteen.Leaves.Strip364
