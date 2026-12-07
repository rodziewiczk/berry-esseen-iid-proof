module

public import Step15.CountPlacement.Strip232

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip232

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input13 : CountLeafInput :=
  ⟨(55/64),
   [],
   [⟨4, (29/105), (233/840), (-1/4), (-2194887641/10000000000), (693583321/400000000), (-5750000000000000000000/24275416231019018876433), 2⟩],
   [⟨4, (29/105), (233/840), 0, (76449671/2500000000), (693583321/400000000), (-750000000000000000000/8091805410339672958811), 2⟩],
   (-5639416638749013460109799309065790291/20071209359761389673250000000000000000)⟩

theorem checked13 : input13.check 15 strip232Cell13 strip232Box3.domain := by decide +kernel

def input14 : CountLeafInput :=
  ⟨(55/64),
   [],
   [⟨4, (29/105), (233/840), 0, (76449671/2500000000), (693583321/400000000), (-750000000000000000000/8091805410339672958811), 2⟩],
   [⟨4, (29/105), (233/840), (1/8), (1570990449/10000000000), (693583321/400000000), (-500000000000000000000/24275416231019018876433), 2⟩],
   (-5745317462841796875/160569674878091117386)⟩

theorem checked14 : input14.check 15 strip232Cell14 strip232Box3.domain := by decide +kernel

def input15 : CountLeafInput :=
  ⟨(55/64),
   [],
   [⟨4, (29/105), (233/840), (1/8), (1570990449/10000000000), (693583321/400000000), (-500000000000000000000/24275416231019018876433), 2⟩],
   [⟨4, (29/105), (233/840), (3/16), (2204702277/10000000000), (693583321/400000000), (9765625000000000000/632172297824152693923), 2⟩],
   (7854328125/78834818696)⟩

theorem checked15 : input15.check 15 strip232Cell15 strip232Box3.domain := by decide +kernel

def input16 : CountLeafInput :=
  ⟨(41/64),
   [(5/4)],
   [⟨5, (29/105), (233/840), (-13/16), (-3686854443/5000000000), (693583321/400000000), (9765625000000000000/632172297824152693923), 2⟩],
   [⟨5, (29/105), (233/840), (-3/4), (-6619237221/10000000000), (693583321/400000000), (97656250000000000000/1896516893472458081769), 2⟩],
   (4712596875/19708704674)⟩

theorem checked16 : input16.check 15 strip232Cell16 strip232Box3.domain := by decide +kernel

def input17 : CountLeafInput :=
  ⟨(41/64),
   [1],
   [⟨5, (29/105), (233/840), (-3/4), (-6619237221/10000000000), (693583321/400000000), (97656250000000000000/1896516893472458081769), 2⟩],
   [⟨5, (29/105), (233/840), (-1/2), (-725004417/2000000000), (693583321/400000000), (19531250000000000000/99816678603813583251), 2⟩],
   (156706041418192434861/394174093480000000000)⟩

theorem checked17 : input17.check 15 strip232Cell17 strip232Box3.domain := by decide +kernel

def lookup3 : ℕ → Option (CertifiedRectangle strip232Box3.domain 15)
  | 13 => some ⟨strip232Cell13, input13.certify checked13⟩
  | 14 => some ⟨strip232Cell14, input14.certify checked14⟩
  | 15 => some ⟨strip232Cell15, input15.certify checked15⟩
  | 16 => some ⟨strip232Cell16, input16.certify checked16⟩
  | 17 => some ⟨strip232Cell17, input17.certify checked17⟩
  | _ => none

theorem covers3 : strip232Box3.checkLeaves lookup3 := by decide +kernel

end Sharp.Step15.Leaves.Strip232
