module

public import Step16.CountPlacement.Strip224

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip224

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input9 : CountLeafInput :=
  ⟨(57/64),
   [],
   [⟨4, (4/15), (15/56), (-1/2), (-4518928623/10000000000), (17713709669/10000000000), (-13750000000/30998991919), 3⟩],
   [⟨4, (4/15), (15/56), 0, (306329839/10000000000), (17713709669/10000000000), (-5000000000/30998991919), 2⟩],
   (-4487453825695992926338812727444159999/8208344272805304540000000000000000000)⟩

theorem checked9 : input9.check 16 strip224Cell9 strip224Box3.domain := by decide +kernel

def input10 : CountLeafInput :=
  ⟨(57/64),
   [],
   [⟨4, (4/15), (15/56), 0, (306329839/10000000000), (17713709669/10000000000), (-5000000000/30998991919), 2⟩],
   [⟨4, (4/15), (15/56), (1/8), (31213113/200000000), (17713709669/10000000000), (-2812500000/30998991919), 2⟩],
   (-120260047437500000/410417213640265227)⟩

theorem checked10 : input10.check 16 strip224Cell10 strip224Box3.domain := by decide +kernel

def input11 : CountLeafInput :=
  ⟨(57/64),
   [],
   [⟨4, (4/15), (15/56), (1/8), (31213113/200000000), (17713709669/10000000000), (-2812500000/30998991919), 2⟩],
   [⟨4, (4/15), (15/56), (3/16), (438245559/2000000000), (17713709669/10000000000), (-1718750000/30998991919), 2⟩],
   (-1084981703228515625/6566675418244243632)⟩

theorem checked11 : input11.check 16 strip224Cell11 strip224Box3.domain := by decide +kernel

def input12 : CountLeafInput :=
  ⟨(43/64),
   [(5/4)],
   [⟨5, (4/15), (15/56), (-13/16), (-936152269/1250000000), (17713709669/10000000000), (-1718750000/30998991919), 2⟩],
   [⟨5, (4/15), (15/56), (-3/4), (-6765272837/10000000000), (17713709669/10000000000), (-625000000/30998991919), 2⟩],
   (-20819122837890625/596970492567658512)⟩

theorem checked12 : input12.check 16 strip224Cell12 strip224Box3.domain := by decide +kernel

def input13 : CountLeafInput :=
  ⟨(43/64),
   [1],
   [⟨5, (4/15), (15/56), (-3/4), (-6765272837/10000000000), (17713709669/10000000000), (-625000000/30998991919), 2⟩],
   [⟨5, (4/15), (15/56), (-1/2), (-3873344863/10000000000), (17713709669/10000000000), (7500000000000000000000/61997983852015499495963), 2⟩],
   (5531065357124737791/15566025682240000000)⟩

theorem checked13 : input13.check 16 strip224Cell13 strip224Box3.domain := by decide +kernel

def lookup3 : ℕ → Option (CertifiedRectangle strip224Box3.domain 16)
  | 9 => some ⟨strip224Cell9, input9.certify checked9⟩
  | 10 => some ⟨strip224Cell10, input10.certify checked10⟩
  | 11 => some ⟨strip224Cell11, input11.certify checked11⟩
  | 12 => some ⟨strip224Cell12, input12.certify checked12⟩
  | 13 => some ⟨strip224Cell13, input13.certify checked13⟩
  | _ => none

theorem covers3 : strip224Box3.checkLeaves lookup3 := by decide +kernel

end Sharp.Step16.Leaves.Strip224
