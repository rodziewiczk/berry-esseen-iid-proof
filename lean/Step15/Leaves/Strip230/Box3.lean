module

public import Step15.CountPlacement.Strip230

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip230

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input12 : CountLeafInput :=
  ⟨(27/32),
   [1],
   [⟨4, (23/84), (8588733019749/31250000000000), (-1/2), (-2289809707/5000000000), (691611561/400000000), (-6225918494795200000000/17290289022432190453803), 3⟩],
   [⟨4, (23/84), (8588733019749/31250000000000), (-1/4), (-2144659937/10000000000), (691611561/400000000), (-1241972831598400000000/5763429674144063484601), 2⟩],
   (-164100563176355902084316179265685000000/231459386273666474366442259254778528423)⟩

theorem checked12 : input12.check 15 strip230Cell12 strip230Box3.domain := by decide +kernel

def input13 : CountLeafInput :=
  ⟨(27/32),
   [],
   [⟨4, (23/84), (11/40), (-1/4), (-33917941/156250000), (8646711803/5000000000), (-1875000000000000000000/8646711801069263179109), 2⟩],
   [⟨4, (23/84), (11/40), 0, (340204421/10000000000), (8646711803/5000000000), (-625000000000000000000/8646711801069263179109), 2⟩],
   (-32820112635271180416863235853137/154384883549571171875000000000000)⟩

theorem checked13 : input13.check 15 strip230Cell13 strip230Box3.domain := by decide +kernel

def input14 : CountLeafInput :=
  ⟨(27/32),
   [],
   [⟨4, (23/84), (11/40), 0, (340204421/10000000000), (8646711803/5000000000), (-625000000000000000000/8646711801069263179109), 2⟩],
   [⟨4, (23/84), (11/40), (1/8), (160808447/1000000000), (8646711803/5000000000), 0, 2⟩],
   (62834625/1564037743)⟩

theorem checked14 : input14.check 15 strip230Cell14 strip230Box3.domain := by decide +kernel

def input15 : CountLeafInput :=
  ⟨(27/32),
   [],
   [⟨4, (23/84), (11/40), (1/8), (160808447/1000000000), (8646711803/5000000000), 0, 2⟩],
   [⟨4, (23/84), (11/40), (3/16), (112121923/500000000), (8646711803/5000000000), (781250000000000000/21616779507519968559), 2⟩],
   (565511625/3128075486)⟩

theorem checked15 : input15.check 15 strip230Cell15 strip230Box3.domain := by decide +kernel

def input16 : CountLeafInput :=
  ⟨(41/64),
   [(5/4)],
   [⟨5, (23/84), (11/40), (-13/16), (-3648332549/5000000000), (8646711803/5000000000), (781250000000000000/21616779507519968559), 2⟩],
   [⟨5, (23/84), (11/40), (-3/4), (-6532928153/10000000000), (8646711803/5000000000), (1562500000000000000/21616779507519968559), 2⟩],
   (502677000/1564037743)⟩

theorem checked16 : input16.check 15 strip230Cell16 strip230Box3.domain := by decide +kernel

def input17 : CountLeafInput :=
  ⟨(41/64),
   [1],
   [⟨5, (23/84), (11/40), (-3/4), (-6532928153/10000000000), (8646711803/5000000000), (1562500000000000000/21616779507519968559), 2⟩],
   [⟨5, (23/84), (11/40), (-1/2), (-3507705827/10000000000), (8646711803/5000000000), (1562500000000000000/7205593169173322853), 3⟩],
   (1532243624152913343/3910094357500000000)⟩

theorem checked17 : input17.check 15 strip230Cell17 strip230Box3.domain := by decide +kernel

def lookup3 : ℕ → Option (CertifiedRectangle strip230Box3.domain 15)
  | 12 => some ⟨strip230Cell12, input12.certify checked12⟩
  | 13 => some ⟨strip230Cell13, input13.certify checked13⟩
  | 14 => some ⟨strip230Cell14, input14.certify checked14⟩
  | 15 => some ⟨strip230Cell15, input15.certify checked15⟩
  | 16 => some ⟨strip230Cell16, input16.certify checked16⟩
  | 17 => some ⟨strip230Cell17, input17.certify checked17⟩
  | _ => none

theorem covers3 : strip230Box3.checkLeaves lookup3 := by decide +kernel

end Sharp.Step15.Leaves.Strip230
