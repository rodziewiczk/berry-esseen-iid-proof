module

public import Step15.CountPlacement.Strip232

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip232

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input5 : CountLeafInput :=
  ⟨(55/64),
   [(5/4)],
   [⟨4, (29/105), (233/840), (-3/4), (-1725041897/2500000000), (693583321/400000000), (-4250000000000000000000/8091805410339672958811), 3⟩],
   [⟨4, (29/105), (233/840), (-1/2), (-4612024779/10000000000), (693583321/400000000), (-9250000000000000000000/24275416231019018876433), 3⟩],
   (-248005251241187178928731949832764413753/216070139094256094728000000000000000000)⟩

theorem checked5 : input5.check 15 strip232Cell5 strip232Box1.domain := by decide +kernel

def input6 : CountLeafInput :=
  ⟨(55/64),
   [1],
   [⟨4, (29/105), (233/840), (-1/2), (-4612024779/10000000000), (693583321/400000000), (-9250000000000000000000/24275416231019018876433), 3⟩],
   [⟨4, (29/105), (233/840), (-3/8), (-3416908653/10000000000), (693583321/400000000), (-2500000000000000000000/8091805410339672958811), 2⟩],
   (-1783385494775390625/1862673612881518058)⟩

theorem checked6 : input6.check 15 strip232Cell6 strip232Box1.domain := by decide +kernel

def input7 : CountLeafInput :=
  ⟨(55/64),
   [1],
   [⟨4, (29/105), (233/840), (-3/8), (-3416908653/10000000000), (693583321/400000000), (-2500000000000000000000/8091805410339672958811), 2⟩],
   [⟨4, (29/105), (233/840), (-5/16), (-702225759/2500000000), (693583321/400000000), (-6625000000000000000000/24275416231019018876433), 2⟩],
   (-23349698148779296875/27008767386782011841)⟩

theorem checked7 : input7.check 15 strip232Cell7 strip232Box1.domain := by decide +kernel

def input8 : CountLeafInput :=
  ⟨(55/64),
   [],
   [⟨4, (29/105), (233/840), (-5/16), (-702225759/2500000000), (693583321/400000000), (-6625000000000000000000/24275416231019018876433), 2⟩],
   [⟨4, (29/105), (233/840), (-1/4), (-2194887641/10000000000), (693583321/400000000), (-5750000000000000000000/24275416231019018876433), 2⟩],
   (-81469178547216796875/108035069547128047364)⟩

theorem checked8 : input8.check 15 strip232Cell8 strip232Box1.domain := by decide +kernel

def input9 : CountLeafInput :=
  ⟨(55/64),
   [],
   [⟨4, (29/105), (233/840), (-1/4), (-2194887641/10000000000), (693583321/400000000), (-5750000000000000000000/24275416231019018876433), 2⟩],
   [⟨4, (29/105), (233/840), 0, (76449671/2500000000), (693583321/400000000), (-750000000000000000000/8091805410339672958811), 2⟩],
   (-1624524834351361018881/2353785345026789797888)⟩

theorem checked9 : input9.check 15 strip232Cell9 strip232Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip232Box1.domain 15)
  | 5 => some ⟨strip232Cell5, input5.certify checked5⟩
  | 6 => some ⟨strip232Cell6, input6.certify checked6⟩
  | 7 => some ⟨strip232Cell7, input7.certify checked7⟩
  | 8 => some ⟨strip232Cell8, input8.certify checked8⟩
  | 9 => some ⟨strip232Cell9, input9.certify checked9⟩
  | _ => none

theorem covers1 : strip232Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step15.Leaves.Strip232
