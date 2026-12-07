module

public import Step16.CountPlacement.Strip235

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip235

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input27 : CountLeafInput :=
  ⟨(61/64),
   [],
   [⟨4, (47/168), (59/210), 0, (119865639/5000000000), (17978571271/10000000000), (-26000000000/94387499157), 2⟩],
   [⟨4, (47/168), (59/210), (1/8), (1479850253/10000000000), (17978571271/10000000000), (-19437500000/94387499157), 2⟩],
   (-17192923205784034840313098669461215349507/24804337493779151128356250000000000000000)⟩

theorem checked27 : input27.check 16 strip235Cell27 strip235Box3.domain := by decide +kernel

def input28 : CountLeafInput :=
  ⟨(61/64),
   [],
   [⟨4, (47/168), (59/210), (1/8), (1479850253/10000000000), (17978571271/10000000000), (-19437500000/94387499157), 2⟩],
   [⟨4, (47/168), (59/210), (3/16), (2106976733/10000000000), (17978571271/10000000000), (-16156250000/94387499157), 2⟩],
   (-2261619414878512500000/3968693999004664180537)⟩

theorem checked28 : input28.check 16 strip235Cell28 strip235Box3.domain := by decide +kernel

def input29 : CountLeafInput :=
  ⟨(23/32),
   [(5/4)],
   [⟨5, (47/168), (157/560), (-13/16), (-476802569/625000000), (17966948113/10000000000), (-1304687500/7860539799), 2⟩],
   [⟨5, (47/168), (157/560), (-3/4), (-6951140743/10000000000), (17966948113/10000000000), (-343750000/2620179933), 2⟩],
   (-3542676348545312500/7859975438454960117)⟩

theorem checked29 : input29.check 16 strip235Cell29 strip235Box3.domain := by decide +kernel

def input30 : CountLeafInput :=
  ⟨(23/32),
   [(5/4)],
   [⟨5, (157/560), (59/210), (-13/16), (-305485133/400000000), (17978571271/10000000000), (-16156250000/94387499157), 2⟩],
   [⟨5, (157/560), (59/210), (-3/4), (-6961434543/10000000000), (17978571271/10000000000), (-12875000000/94387499157), 2⟩],
   (-20682791616390750000000/44153901531743293013321)⟩

theorem checked30 : input30.check 16 strip235Cell30 strip235Box3.domain := by decide +kernel

def input31 : CountLeafInput :=
  ⟨(23/32),
   [1],
   [⟨5, (47/168), (59/210), (-3/4), (-7063126557/10000000000), (17978571271/10000000000), (-12875000000/94387499157), 2⟩],
   [⟨5, (47/168), (59/210), (-1/2), (-4332181597/10000000000), (17978571271/10000000000), (500000000000000000000/188774998356047193749589), 2⟩],
   (167559000000/3190990958221)⟩

theorem checked31 : input31.check 16 strip235Cell31 strip235Box3.domain := by decide +kernel

def input32 : CountLeafInput :=
  ⟨(23/32),
   [(7/4)],
   [⟨5, (47/168), (59/210), (-1/2), (-4332181597/10000000000), (17978571271/10000000000), (500000000000000000000/188774998356047193749589), 2⟩],
   [⟨5, (47/168), (59/210), 0, (267815991/2500000000), (17978571271/10000000000), (53000000000000000000000/188774998356047193749589), 3⟩],
   (25206182540599790457/72522521777750000000)⟩

theorem checked32 : input32.check 16 strip235Cell32 strip235Box3.domain := by decide +kernel

def lookup3 : ℕ → Option (CertifiedRectangle strip235Box3.domain 16)
  | 27 => some ⟨strip235Cell27, input27.certify checked27⟩
  | 28 => some ⟨strip235Cell28, input28.certify checked28⟩
  | 29 => some ⟨strip235Cell29, input29.certify checked29⟩
  | 30 => some ⟨strip235Cell30, input30.certify checked30⟩
  | 31 => some ⟨strip235Cell31, input31.certify checked31⟩
  | 32 => some ⟨strip235Cell32, input32.certify checked32⟩
  | _ => none

theorem covers3 : strip235Box3.checkLeaves lookup3 := by decide +kernel

end Sharp.Step16.Leaves.Strip235
