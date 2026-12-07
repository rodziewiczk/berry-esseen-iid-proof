module

public import Step15.CountPlacement.Strip232

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip232

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(55/64),
   [(5/4)],
   [⟨4, (29/105), (233/840), (-3/4), (-1725041897/2500000000), (693583321/400000000), (-4250000000000000000000/8091805410339672958811), 3⟩],
   [⟨4, (29/105), (233/840), (-1/2), (-4612024779/10000000000), (693583321/400000000), (-9250000000000000000000/24275416231019018876433), 3⟩],
   (-1275922758435472971081170315685739815759/1113869390078312285728000000000000000000)⟩

theorem checked0 : input0.check 15 strip232Cell0 strip232Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(55/64),
   [1],
   [⟨4, (29/105), (233/840), (-1/2), (-4612024779/10000000000), (693583321/400000000), (-9250000000000000000000/24275416231019018876433), 3⟩],
   [⟨4, (29/105), (233/840), (-3/8), (-3416908653/10000000000), (693583321/400000000), (-2500000000000000000000/8091805410339672958811), 2⟩],
   (-2292924207568359375/2400580582065328202)⟩

theorem checked1 : input1.check 15 strip232Cell1 strip232Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(55/64),
   [(3/2)],
   [⟨4, (29/105), (233/840), (-3/8), (-3416908653/10000000000), (693583321/400000000), (-2500000000000000000000/8091805410339672958811), 2⟩],
   [⟨4, (29/105), (233/840), (-5/16), (-702225759/2500000000), (693583321/400000000), (-6625000000000000000000/24275416231019018876433), 2⟩],
   (-30021040477001953125/34808418439947258929)⟩

theorem checked2 : input2.check 15 strip232Cell2 strip232Box0.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(55/64),
   [],
   [⟨4, (29/105), (233/840), (-5/16), (-702225759/2500000000), (693583321/400000000), (-6625000000000000000000/24275416231019018876433), 2⟩],
   [⟨4, (29/105), (233/840), (-1/4), (-2194887641/10000000000), (693583321/400000000), (-5750000000000000000000/24275416231019018876433), 2⟩],
   (-104746086703564453125/139233673759789035716)⟩

theorem checked3 : input3.check 15 strip232Cell3 strip232Box0.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(55/64),
   [],
   [⟨4, (29/105), (233/840), (-1/4), (-2194887641/10000000000), (693583321/400000000), (-5750000000000000000000/24275416231019018876433), 2⟩],
   [⟨4, (29/105), (233/840), 0, (76449671/2500000000), (693583321/400000000), (-750000000000000000000/8091805410339672958811), 2⟩],
   (-98167714990089387283809/142575281930023972573184)⟩

theorem checked4 : input4.check 15 strip232Cell4 strip232Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip232Box0.domain 15)
  | 0 => some ⟨strip232Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip232Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip232Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip232Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip232Cell4, input4.certify checked4⟩
  | _ => none

theorem covers0 : strip232Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step15.Leaves.Strip232
