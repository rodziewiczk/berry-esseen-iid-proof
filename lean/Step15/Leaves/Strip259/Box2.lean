module

public import Step15.CountPlacement.Strip259

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip259

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input19 : CountLeafInput :=
  ⟨1,
   [],
   [⟨4, (37/120), (13/42), (-1/2), (-4427216337/10000000000), (8952349291/5000000000), (-40000000000000000000000/62666445021676010185503), 4⟩],
   [⟨4, (37/120), (13/42), 0, (178007389/10000000000), (8952349291/5000000000), (-7500000000000000000000/20888815007225336728501), 3⟩],
   (-381214276997715607733522061866339391/360976462029715256661500000000000000)⟩

theorem checked19 : input19.check 15 strip259Cell19 strip259Box2.domain := by decide +kernel

def input20 : CountLeafInput :=
  ⟨1,
   [2],
   [⟨4, (37/120), (13/42), 0, (178007389/10000000000), (8952349291/5000000000), (-7500000000000000000000/20888815007225336728501), 3⟩],
   [⟨4, (37/120), (13/42), (1/8), (14136127/100000000), (8952349291/5000000000), (-18125000000000000000000/62666445021676010185503), 2⟩],
   (-631736948925000000000/721952924059430513323)⟩

theorem checked20 : input20.check 15 strip259Cell20 strip259Box2.domain := by decide +kernel

def input21 : CountLeafInput :=
  ⟨(3/4),
   [(5/4)],
   [⟨5, (37/120), (13/42), (-7/8), (-8558601301/10000000000), (8952349291/5000000000), (-18125000000000000000000/62666445021676010185503), 2⟩],
   [⟨5, (37/120), (13/42), (-3/4), (-113640949/156250000), (8952349291/5000000000), (-13750000000000000000000/62666445021676010185503), 2⟩],
   (-485289378646875000000/721952924059430513323)⟩

theorem checked21 : input21.check 15 strip259Cell21 strip259Box2.domain := by decide +kernel

def input22 : CountLeafInput :=
  ⟨1,
   [0],
   [⟨4, (37/120), (13/42), (1/4), (2674410989/10000000000), (8952349291/5000000000), (-13750000000000000000000/62666445021676010185503), 2⟩],
   [⟨4, (37/120), (13/42), (1/2), (656043939/1250000000), (8952349291/5000000000), (-5000000000000000000000/62666445021676010185503), 2⟩],
   (-189373745183184258053499/288781169623772205329200)⟩

theorem checked22 : input22.check 15 strip259Cell22 strip259Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip259Box2.domain 15)
  | 19 => some ⟨strip259Cell19, input19.certify checked19⟩
  | 20 => some ⟨strip259Cell20, input20.certify checked20⟩
  | 21 => some ⟨strip259Cell21, input21.certify checked21⟩
  | 22 => some ⟨strip259Cell22, input22.certify checked22⟩
  | _ => none

theorem covers2 : strip259Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Step15.Leaves.Strip259
