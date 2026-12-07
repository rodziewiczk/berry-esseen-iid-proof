module

public import Step15.CountPlacement.Strip306

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip306

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input2 : CountLeafInput :=
  ⟨(31/32),
   [],
   [⟨5, (51/140), (613/1680), 0, 0, (9322208221/5000000000), (-265000000000000000000/1044087320685061214709), 2⟩, ⟨5, (613/1680), (307/840), 0, 0, (74603487/40000000), (-16875000000000000000000/65278051115955667864861), 2⟩],
   [⟨5, (51/140), (307/840), (1/8), (1169914713/10000000000), (74603487/40000000), (-12500000000000000000000/65278051115955667864861), 2⟩],
   (-727518675493934615891204543900389659/1299623257346861288375000000000000000)⟩

theorem checked2 : input2.check 15 strip306Cell2 strip306Box1.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(31/32),
   [],
   [⟨5, (51/140), (613/1680), (1/8), (1264387057/10000000000), (9322208221/5000000000), (-65000000000000000000/348029106895020404903), 2⟩],
   [⟨5, (51/140), (613/1680), (3/16), (1899074459/10000000000), (9322208221/5000000000), (-160000000000000000000/1044087320685061214709), 2⟩],
   (-482603967021093750000/1052509624587311462773)⟩

theorem checked3 : input3.check 15 strip306Cell3 strip306Box1.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(31/32),
   [],
   [⟨5, (613/1680), (307/840), (1/8), (632529023/5000000000), (74603487/40000000), (-12500000000000000000000/65278051115955667864861), 2⟩],
   [⟨5, (613/1680), (307/840), (3/16), (1899772949/10000000000), (74603487/40000000), (-10312500000000000000000/65278051115955667864861), 2⟩],
   (-40343279246550000000000/85397868010925363041511)⟩

theorem checked4 : input4.check 15 strip306Cell4 strip306Box1.domain := by decide +kernel

def input5 : CountLeafInput :=
  ⟨(31/32),
   [(-1/8), (12823/8192)],
   [⟨5, (51/140), (307/840), (3/16), (112741601/625000000), (74603487/40000000), (-10312500000000000000000/65278051115955667864861), 2⟩],
   [⟨5, (51/140), (307/840), (1/4), (2441181187/10000000000), (74603487/40000000), (-8125000000000000000000/65278051115955667864861), 2⟩],
   (-70408850473828125000/197542735116722915833)⟩

theorem checked5 : input5.check 15 strip306Cell5 strip306Box1.domain := by decide +kernel

def input6 : CountLeafInput :=
  ⟨(31/32),
   [0],
   [⟨5, (51/140), (307/840), (1/4), (2441181187/10000000000), (74603487/40000000), (-8125000000000000000000/65278051115955667864861), 2⟩],
   [⟨5, (51/140), (307/840), (1/2), (5009947673/10000000000), (74603487/40000000), (39062500000000000000/4079878195595497768557), 2⟩],
   (349081250000/5460749404587)⟩

theorem checked6 : input6.check 15 strip306Cell6 strip306Box1.domain := by decide +kernel

def input7 : CountLeafInput :=
  ⟨(3/4),
   [(7/4)],
   [⟨6, (51/140), (307/840), (-1/2), (-1188572521/2500000000), (74603487/40000000), (39062500000000000000/4079878195595497768557), 2⟩],
   [⟨6, (51/140), (307/840), 0, (5654473/100000000), (74603487/40000000), (1132812500000000000000/4079878195595497768557), 3⟩],
   (19404565102912910669/54607494045870000000)⟩

theorem checked7 : input7.check 15 strip306Cell7 strip306Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip306Box1.domain 15)
  | 2 => some ⟨strip306Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip306Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip306Cell4, input4.certify checked4⟩
  | 5 => some ⟨strip306Cell5, input5.certify checked5⟩
  | 6 => some ⟨strip306Cell6, input6.certify checked6⟩
  | 7 => some ⟨strip306Cell7, input7.certify checked7⟩
  | _ => none

theorem covers1 : strip306Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step15.Leaves.Strip306
