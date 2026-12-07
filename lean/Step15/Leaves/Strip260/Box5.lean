module

public import Step15.CountPlacement.Strip260

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip260

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input47 : CountLeafInput :=
  ⟨(49/64),
   [],
   [⟨5, (13/42), (87/280), (-3/16), (-1364451411/10000000000), (17923626239/10000000000), (83007812500000000000/980198310124882186317), 2⟩],
   [⟨5, (13/42), (87/280), (-1/8), (-4412107/62500000), (17923626239/10000000000), (39062500000000000000/326732770041627395439), 2⟩],
   (10472437500/22344370921)⟩

theorem checked47 : input47.check 15 strip260Cell47 strip260Box5.domain := by decide +kernel

def input48 : CountLeafInput :=
  ⟨(49/64),
   [],
   [⟨5, (13/42), (87/280), (-1/8), (-4412107/62500000), (17923626239/10000000000), (39062500000000000000/326732770041627395439), 2⟩],
   [⟨5, (13/42), (87/280), 0, (300463/5000000), (17923626239/10000000000), (185546875000000000000/980198310124882186317), 2⟩],
   (209448750000/290476821973)⟩

theorem checked48 : input48.check 15 strip260Cell48 strip260Box5.domain := by decide +kernel

def input49 : CountLeafInput :=
  ⟨(49/64),
   [],
   [⟨5, (13/42), (87/280), 0, (300463/5000000), (17923626239/10000000000), (185546875000000000000/980198310124882186317), 2⟩],
   [⟨5, (13/42), (87/280), (1/4), (630926751/2000000000), (17923626239/10000000000), (107421875000000000000/326732770041627395439), 3⟩],
   (356062875000/290476821973)⟩

theorem checked49 : input49.check 15 strip260Cell49 strip260Box5.domain := by decide +kernel

def input50 : CountLeafInput :=
  ⟨(19/32),
   [1],
   [⟨6, (13/42), (87/280), (-3/4), (-576945479/1000000000), (17923626239/10000000000), (107421875000000000000/326732770041627395439), 3⟩],
   [⟨6, (13/42), (87/280), (-1/2), (-2498044437/10000000000), (17923626239/10000000000), (458984375000000000000/980198310124882186317), 4⟩],
   (17714550611562270123/11619072878920000000)⟩

theorem checked50 : input50.check 15 strip260Cell50 strip260Box5.domain := by decide +kernel

def lookup5 : ℕ → Option (CertifiedRectangle strip260Box5.domain 15)
  | 47 => some ⟨strip260Cell47, input47.certify checked47⟩
  | 48 => some ⟨strip260Cell48, input48.certify checked48⟩
  | 49 => some ⟨strip260Cell49, input49.certify checked49⟩
  | 50 => some ⟨strip260Cell50, input50.certify checked50⟩
  | _ => none

theorem covers5 : strip260Box5.checkLeaves lookup5 := by decide +kernel

end Sharp.Step15.Leaves.Strip260
