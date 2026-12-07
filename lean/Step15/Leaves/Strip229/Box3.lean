module

public import Step15.CountPlacement.Strip229

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip229

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input9 : CountLeafInput :=
  ⟨(27/32),
   [(3/2)],
   [⟨4, (229/840), (23/84), (-1/2), (-2299809377/5000000000), (17270112991/10000000000), (-10625000000000000000/30222697733675899669), 3⟩],
   [⟨4, (229/840), (23/84), (-1/4), (-2157324473/10000000000), (17270112991/10000000000), (-6250000000000000000/30222697733675899669), 2⟩],
   (-45519890141176392598384034751489144189/67566846114815371610000000000000000000)⟩

theorem checked9 : input9.check 15 strip229Cell9 strip229Box3.domain := by decide +kernel

def input10 : CountLeafInput :=
  ⟨(27/32),
   [],
   [⟨4, (229/840), (23/84), (-1/4), (-2157324473/10000000000), (17270112991/10000000000), (-6250000000000000000/30222697733675899669), 2⟩],
   [⟨4, (229/840), (23/84), 0, (71768901/2000000000), (17270112991/10000000000), (-1875000000000000000/30222697733675899669), 2⟩],
   (-1200200665869140625/6756684611481537161)⟩

theorem checked10 : input10.check 15 strip229Cell10 strip229Box3.domain := by decide +kernel

def input11 : CountLeafInput :=
  ⟨(27/32),
   [],
   [⟨4, (229/840), (23/84), 0, (71768901/2000000000), (17270112991/10000000000), (-1875000000000000000/30222697733675899669), 2⟩],
   [⟨4, (229/840), (23/84), (1/8), (203511557/1250000000), (17270112991/10000000000), (39062500000000000000/3777837217557677998983), 2⟩],
   (1047243750000/12980592472367)⟩

theorem checked11 : input11.check 15 strip229Cell11 strip229Box3.domain := by decide +kernel

def input12 : CountLeafInput :=
  ⟨(27/32),
   [],
   [⟨4, (229/840), (23/84), (1/8), (203511557/1250000000), (17270112991/10000000000), (39062500000000000000/3777837217557677998983), 2⟩],
   [⟨4, (229/840), (23/84), (3/16), (1131387861/5000000000), (17270112991/10000000000), (19531250000000000000/419759690839741999887), 2⟩],
   (2879920312500/12980592472367)⟩

theorem checked12 : input12.check 15 strip229Cell12 strip229Box3.domain := by decide +kernel

def input13 : CountLeafInput :=
  ⟨(41/64),
   [(5/4)],
   [⟨5, (229/840), (23/84), (-13/16), (-725574441/1000000000), (17270112991/10000000000), (19531250000000000000/419759690839741999887), 2⟩],
   [⟨5, (229/840), (23/84), (-3/4), (-324365317/500000000), (17270112991/10000000000), (312500000000000000000/3777837217557677998983), 2⟩],
   (4712596875000/12980592472367)⟩

theorem checked13 : input13.check 15 strip229Cell13 strip229Box3.domain := by decide +kernel

def input14 : CountLeafInput :=
  ⟨(41/64),
   [1],
   [⟨5, (229/840), (23/84), (-3/4), (-324365317/500000000), (17270112991/10000000000), (312500000000000000000/3777837217557677998983), 2⟩],
   [⟨5, (229/840), (23/84), (-1/2), (-3446380793/10000000000), (17270112991/10000000000), (859375000000000000000/3777837217557677998983), 3⟩],
   (10212194329677758439/25961184944734000000)⟩

theorem checked14 : input14.check 15 strip229Cell14 strip229Box3.domain := by decide +kernel

def lookup3 : ℕ → Option (CertifiedRectangle strip229Box3.domain 15)
  | 9 => some ⟨strip229Cell9, input9.certify checked9⟩
  | 10 => some ⟨strip229Cell10, input10.certify checked10⟩
  | 11 => some ⟨strip229Cell11, input11.certify checked11⟩
  | 12 => some ⟨strip229Cell12, input12.certify checked12⟩
  | 13 => some ⟨strip229Cell13, input13.certify checked13⟩
  | 14 => some ⟨strip229Cell14, input14.certify checked14⟩
  | _ => none

theorem covers3 : strip229Box3.checkLeaves lookup3 := by decide +kernel

end Sharp.Step15.Leaves.Strip229
