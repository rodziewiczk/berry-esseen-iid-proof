module

public import Step15.CountPlacement.Strip232

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip232

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input10 : CountLeafInput :=
  ⟨(55/64),
   [],
   [⟨4, (29/105), (233/840), (-1/2), (-4612024779/10000000000), (693583321/400000000), (-9250000000000000000000/24275416231019018876433), 3⟩],
   [⟨4, (29/105), (233/840), 0, (76449671/2500000000), (693583321/400000000), (-750000000000000000000/8091805410339672958811), 2⟩],
   (-16924003077044816249284482448832036217/58893778651738614936250000000000000000)⟩

theorem checked10 : input10.check 15 strip232Cell10 strip232Box2.domain := by decide +kernel

def input11 : CountLeafInput :=
  ⟨(55/64),
   [],
   [⟨4, (29/105), (233/840), 0, (76449671/2500000000), (693583321/400000000), (-750000000000000000000/8091805410339672958811), 2⟩],
   [⟨4, (29/105), (233/840), (1/4), (567612277/2000000000), (693583321/400000000), (97656250000000000000/1896516893472458081769), 2⟩],
   (4712596875/19708704674)⟩

theorem checked11 : input11.check 15 strip232Cell11 strip232Box2.domain := by decide +kernel

def input12 : CountLeafInput :=
  ⟨(55/64),
   [0],
   [⟨4, (29/105), (233/840), (1/4), (567612277/2000000000), (693583321/400000000), (97656250000000000000/1896516893472458081769), 2⟩],
   [⟨4, (29/105), (233/840), (1/2), (5351626197/10000000000), (693583321/400000000), (19531250000000000000/99816678603813583251), 2⟩],
   (155552602401734931603/394174093480000000000)⟩

theorem checked12 : input12.check 15 strip232Cell12 strip232Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip232Box2.domain 15)
  | 10 => some ⟨strip232Cell10, input10.certify checked10⟩
  | 11 => some ⟨strip232Cell11, input11.certify checked11⟩
  | 12 => some ⟨strip232Cell12, input12.certify checked12⟩
  | _ => none

theorem covers2 : strip232Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Step15.Leaves.Strip232
