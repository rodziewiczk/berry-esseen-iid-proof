module

public import Step15.Cover.Strip287

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip287Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(41/120), (12/35)⟩, ⟨(-3/4), (-1/2)⟩, strip287From0.certified 0 (by decide +kernel)⟩

def strip287Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(41/120), (12/35)⟩, ⟨(-1/2), 0⟩, strip287From0.certified 1 (by decide +kernel)⟩

def strip287Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(41/120), (12/35)⟩, ⟨(-1/2), 0⟩, strip287From0.certified 2 (by decide +kernel)⟩

def strip287Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(41/120), (115/336)⟩, ⟨0, (1/16)⟩, strip287From0.certified 3 (by decide +kernel)⟩

def strip287Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(115/336), (12/35)⟩, ⟨0, (1/16)⟩, strip287From0.certified 4 (by decide +kernel)⟩

def strip287Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(41/120), (383/1120)⟩, ⟨(1/16), (3/32)⟩, strip287From0.certified 5 (by decide +kernel)⟩

def strip287Cell6 : CountRectangle :=
  ⟨6, 5, ⟨(383/1120), (115/336)⟩, ⟨(1/16), (3/32)⟩, strip287From0.certified 6 (by decide +kernel)⟩

def strip287Cell7 : CountRectangle :=
  ⟨7, 5, ⟨(41/120), (2297/6720)⟩, ⟨(3/32), (7/64)⟩, strip287From0.certified 7 (by decide +kernel)⟩

def strip287Cell8 : CountRectangle :=
  ⟨8, 5, ⟨(2297/6720), (383/1120)⟩, ⟨(3/32), (7/64)⟩, strip287From0.certified 8 (by decide +kernel)⟩

def strip287Cell9 : CountRectangle :=
  ⟨9, 5, ⟨(41/120), (2297/6720)⟩, ⟨(7/64), (1/8)⟩, strip287From0.certified 9 (by decide +kernel)⟩

def strip287Cell10 : CountRectangle :=
  ⟨10, 5, ⟨(2297/6720), (383/1120)⟩, ⟨(7/64), (1/8)⟩, strip287From0.certified 10 (by decide +kernel)⟩

def strip287Cell11 : CountRectangle :=
  ⟨11, 5, ⟨(383/1120), (2299/6720)⟩, ⟨(3/32), (7/64)⟩, strip287From0.certified 11 (by decide +kernel)⟩

def strip287Cell12 : CountRectangle :=
  ⟨12, 5, ⟨(2299/6720), (115/336)⟩, ⟨(3/32), (7/64)⟩, strip287From0.certified 12 (by decide +kernel)⟩

def strip287Cell13 : CountRectangle :=
  ⟨13, 5, ⟨(383/1120), (2299/6720)⟩, ⟨(7/64), (1/8)⟩, strip287From0.certified 13 (by decide +kernel)⟩

def strip287Cell14 : CountRectangle :=
  ⟨14, 5, ⟨(2299/6720), (115/336)⟩, ⟨(7/64), (1/8)⟩, strip287From0.certified 14 (by decide +kernel)⟩

def strip287Cell15 : CountRectangle :=
  ⟨15, 5, ⟨(115/336), (1151/3360)⟩, ⟨(1/16), (3/32)⟩, strip287From0.certified 15 (by decide +kernel)⟩

def strip287Cell16 : CountRectangle :=
  ⟨16, 5, ⟨(1151/3360), (12/35)⟩, ⟨(1/16), (3/32)⟩, strip287From16.certified 0 (by decide +kernel)⟩

def strip287Cell17 : CountRectangle :=
  ⟨17, 5, ⟨(115/336), (767/2240)⟩, ⟨(3/32), (7/64)⟩, strip287From16.certified 1 (by decide +kernel)⟩

def strip287Cell18 : CountRectangle :=
  ⟨18, 5, ⟨(767/2240), (1151/3360)⟩, ⟨(3/32), (7/64)⟩, strip287From16.certified 2 (by decide +kernel)⟩

def strip287Cell19 : CountRectangle :=
  ⟨19, 5, ⟨(115/336), (767/2240)⟩, ⟨(7/64), (1/8)⟩, strip287From16.certified 3 (by decide +kernel)⟩

def strip287Cell20 : CountRectangle :=
  ⟨20, 5, ⟨(767/2240), (1151/3360)⟩, ⟨(7/64), (1/8)⟩, strip287From16.certified 4 (by decide +kernel)⟩

def strip287Cell21 : CountRectangle :=
  ⟨21, 5, ⟨(1151/3360), (329/960)⟩, ⟨(3/32), (7/64)⟩, strip287From16.certified 5 (by decide +kernel)⟩

def strip287Cell22 : CountRectangle :=
  ⟨22, 5, ⟨(329/960), (12/35)⟩, ⟨(3/32), (7/64)⟩, strip287From16.certified 6 (by decide +kernel)⟩

def strip287Cell23 : CountRectangle :=
  ⟨23, 5, ⟨(1151/3360), (329/960)⟩, ⟨(7/64), (1/8)⟩, strip287From16.certified 7 (by decide +kernel)⟩

def strip287Cell24 : CountRectangle :=
  ⟨24, 5, ⟨(329/960), (12/35)⟩, ⟨(7/64), (1/8)⟩, strip287From16.certified 8 (by decide +kernel)⟩

def strip287Cell25 : CountRectangle :=
  ⟨25, 5, ⟨(41/120), (2297/6720)⟩, ⟨(1/8), (9/64)⟩, strip287From16.certified 9 (by decide +kernel)⟩

def strip287Cell26 : CountRectangle :=
  ⟨26, 5, ⟨(2297/6720), (383/1120)⟩, ⟨(1/8), (9/64)⟩, strip287From16.certified 10 (by decide +kernel)⟩

def strip287Cell27 : CountRectangle :=
  ⟨27, 5, ⟨(41/120), (2297/6720)⟩, ⟨(9/64), (5/32)⟩, strip287From16.certified 11 (by decide +kernel)⟩

def strip287Cell28 : CountRectangle :=
  ⟨28, 5, ⟨(2297/6720), (383/1120)⟩, ⟨(9/64), (5/32)⟩, strip287From16.certified 12 (by decide +kernel)⟩

def strip287Cell29 : CountRectangle :=
  ⟨29, 5, ⟨(383/1120), (2299/6720)⟩, ⟨(1/8), (9/64)⟩, strip287From16.certified 13 (by decide +kernel)⟩

def strip287Cell30 : CountRectangle :=
  ⟨30, 5, ⟨(2299/6720), (115/336)⟩, ⟨(1/8), (9/64)⟩, strip287From16.certified 14 (by decide +kernel)⟩

def strip287Cell31 : CountRectangle :=
  ⟨31, 5, ⟨(383/1120), (2299/6720)⟩, ⟨(9/64), (5/32)⟩, strip287From16.certified 15 (by decide +kernel)⟩

def strip287Cell32 : CountRectangle :=
  ⟨32, 5, ⟨(2299/6720), (115/336)⟩, ⟨(9/64), (5/32)⟩, strip287From32.certified 0 (by decide +kernel)⟩

def strip287Cell33 : CountRectangle :=
  ⟨33, 5, ⟨(41/120), (2297/6720)⟩, ⟨(5/32), (11/64)⟩, strip287From32.certified 1 (by decide +kernel)⟩

def strip287Cell34 : CountRectangle :=
  ⟨34, 5, ⟨(2297/6720), (383/1120)⟩, ⟨(5/32), (11/64)⟩, strip287From32.certified 2 (by decide +kernel)⟩

def strip287Cell35 : CountRectangle :=
  ⟨35, 6, ⟨(41/120), (383/1120)⟩, ⟨(-53/64), (-13/16)⟩, strip287From32.certified 3 (by decide +kernel)⟩

def strip287Cell36 : CountRectangle :=
  ⟨36, 5, ⟨(383/1120), (2299/6720)⟩, ⟨(5/32), (11/64)⟩, strip287From32.certified 4 (by decide +kernel)⟩

def strip287Cell37 : CountRectangle :=
  ⟨37, 6, ⟨(2299/6720), (115/336)⟩, ⟨(-27/32), (-53/64)⟩, strip287From32.certified 5 (by decide +kernel)⟩

def strip287Cell38 : CountRectangle :=
  ⟨38, 6, ⟨(383/1120), (115/336)⟩, ⟨(-53/64), (-13/16)⟩, strip287From32.certified 6 (by decide +kernel)⟩

def strip287Cell39 : CountRectangle :=
  ⟨39, 5, ⟨(115/336), (767/2240)⟩, ⟨(1/8), (9/64)⟩, strip287From32.certified 7 (by decide +kernel)⟩

def strip287Cell40 : CountRectangle :=
  ⟨40, 5, ⟨(767/2240), (1151/3360)⟩, ⟨(1/8), (9/64)⟩, strip287From32.certified 8 (by decide +kernel)⟩

def strip287Cell41 : CountRectangle :=
  ⟨41, 5, ⟨(115/336), (4601/13440)⟩, ⟨(9/64), (5/32)⟩, strip287From32.certified 9 (by decide +kernel)⟩

def strip287Cell42 : CountRectangle :=
  ⟨42, 5, ⟨(4601/13440), (767/2240)⟩, ⟨(9/64), (5/32)⟩, strip287From32.certified 10 (by decide +kernel)⟩

def strip287Cell43 : CountRectangle :=
  ⟨43, 5, ⟨(767/2240), (4603/13440)⟩, ⟨(9/64), (5/32)⟩, strip287From32.certified 11 (by decide +kernel)⟩

def strip287Cell44 : CountRectangle :=
  ⟨44, 5, ⟨(4603/13440), (1151/3360)⟩, ⟨(9/64), (5/32)⟩, strip287From32.certified 12 (by decide +kernel)⟩

def strip287Cell45 : CountRectangle :=
  ⟨45, 5, ⟨(1151/3360), (307/896)⟩, ⟨(1/8), (9/64)⟩, strip287From32.certified 13 (by decide +kernel)⟩

def strip287Cell46 : CountRectangle :=
  ⟨46, 5, ⟨(307/896), (329/960)⟩, ⟨(1/8), (9/64)⟩, strip287From32.certified 14 (by decide +kernel)⟩

def strip287Cell47 : CountRectangle :=
  ⟨47, 5, ⟨(329/960), (4607/13440)⟩, ⟨(1/8), (9/64)⟩, strip287From32.certified 15 (by decide +kernel)⟩

def strip287Cell48 : CountRectangle :=
  ⟨48, 5, ⟨(4607/13440), (12/35)⟩, ⟨(1/8), (9/64)⟩, strip287From48.certified 0 (by decide +kernel)⟩

def strip287Cell49 : CountRectangle :=
  ⟨49, 5, ⟨(1151/3360), (307/896)⟩, ⟨(9/64), (5/32)⟩, strip287From48.certified 1 (by decide +kernel)⟩

def strip287Cell50 : CountRectangle :=
  ⟨50, 5, ⟨(307/896), (329/960)⟩, ⟨(9/64), (5/32)⟩, strip287From48.certified 2 (by decide +kernel)⟩

def strip287Cell51 : CountRectangle :=
  ⟨51, 5, ⟨(329/960), (4607/13440)⟩, ⟨(9/64), (5/32)⟩, strip287From48.certified 3 (by decide +kernel)⟩

def strip287Cell52 : CountRectangle :=
  ⟨52, 5, ⟨(4607/13440), (12/35)⟩, ⟨(9/64), (5/32)⟩, strip287From48.certified 4 (by decide +kernel)⟩

def strip287Cell53 : CountRectangle :=
  ⟨53, 6, ⟨(115/336), (767/2240)⟩, ⟨(-27/32), (-53/64)⟩, strip287From48.certified 5 (by decide +kernel)⟩

def strip287Cell54 : CountRectangle :=
  ⟨54, 5, ⟨(767/2240), (4603/13440)⟩, ⟨(5/32), (11/64)⟩, strip287From48.certified 6 (by decide +kernel)⟩

def strip287Cell55 : CountRectangle :=
  ⟨55, 5, ⟨(4603/13440), (1151/3360)⟩, ⟨(5/32), (11/64)⟩, strip287From48.certified 7 (by decide +kernel)⟩

def strip287Cell56 : CountRectangle :=
  ⟨56, 6, ⟨(115/336), (1151/3360)⟩, ⟨(-53/64), (-13/16)⟩, strip287From48.certified 8 (by decide +kernel)⟩

def strip287Cell57 : CountRectangle :=
  ⟨57, 5, ⟨(1151/3360), (307/896)⟩, ⟨(5/32), (11/64)⟩, strip287From48.certified 9 (by decide +kernel)⟩

def strip287Cell58 : CountRectangle :=
  ⟨58, 5, ⟨(307/896), (329/960)⟩, ⟨(5/32), (11/64)⟩, strip287From48.certified 10 (by decide +kernel)⟩

def strip287Cell59 : CountRectangle :=
  ⟨59, 5, ⟨(329/960), (4607/13440)⟩, ⟨(5/32), (11/64)⟩, strip287From48.certified 11 (by decide +kernel)⟩

def strip287Cell60 : CountRectangle :=
  ⟨60, 5, ⟨(4607/13440), (12/35)⟩, ⟨(5/32), (11/64)⟩, strip287From48.certified 12 (by decide +kernel)⟩

def strip287Cell61 : CountRectangle :=
  ⟨61, 6, ⟨(1151/3360), (12/35)⟩, ⟨(-53/64), (-13/16)⟩, strip287From48.certified 13 (by decide +kernel)⟩

def strip287Cell62 : CountRectangle :=
  ⟨62, 6, ⟨(41/120), (12/35)⟩, ⟨(-13/16), (-3/4)⟩, strip287From48.certified 14 (by decide +kernel)⟩

def strip287Cell63 : CountRectangle :=
  ⟨63, 6, ⟨(41/120), (12/35)⟩, ⟨(-3/4), (-1/2)⟩, strip287From48.certified 15 (by decide +kernel)⟩

def strip287Cell64 : CountRectangle :=
  ⟨64, 5, ⟨(41/120), (12/35)⟩, ⟨0, (1/2)⟩, strip287From64.certified 0 (by decide +kernel)⟩

def strip287Cell65 : CountRectangle :=
  ⟨65, 6, ⟨(41/120), (12/35)⟩, ⟨(-1/2), 0⟩, strip287From64.certified 1 (by decide +kernel)⟩

def strip287Box0 : CountCover :=
  ⟨⟨⟨(41/120), (12/35)⟩, ⟨(-15571/10000), (-7727/10000)⟩, (15169/100000), (89859/100000), (1331/3125), (64283/100000), (15169/100000), (3031/25000), (101274598903/87500000000), ⟨(189707377/400000000), (970399483/2000000000)⟩, ⟨(-15110090349793/20000000000000), (-1465868902079/4000000000000)⟩⟩,
   [⟨⟨(41/120), (12/35)⟩, [strip287Cell0, strip287Cell1]⟩]⟩

theorem strip287Box0_checked : strip287Box0.check 15 = true := by decide +kernel

def strip287Box1 : CountCover :=
  ⟨⟨⟨(41/120), (12/35)⟩, ⟨(-77271/100000), (20041/50000)⟩, (18197/100000), (87853/100000), (44649/100000), (16669/25000), (18197/100000), (14463/100000), (101274598903/87500000000), ⟨(189707377/400000000), (4872755441/10000000000)⟩, ⟨(-376522685681511/1000000000000000), (97654891793081/500000000000000)⟩⟩,
   [⟨⟨(41/120), (2297/6720)⟩, [strip287Cell2, strip287Cell3, strip287Cell5, strip287Cell7, strip287Cell9, strip287Cell25, strip287Cell27, strip287Cell33, strip287Cell35, strip287Cell62, strip287Cell63]⟩,
    ⟨⟨(2297/6720), (383/1120)⟩, [strip287Cell2, strip287Cell3, strip287Cell5, strip287Cell8, strip287Cell10, strip287Cell26, strip287Cell28, strip287Cell34, strip287Cell35, strip287Cell62, strip287Cell63]⟩,
    ⟨⟨(383/1120), (2299/6720)⟩, [strip287Cell2, strip287Cell3, strip287Cell6, strip287Cell11, strip287Cell13, strip287Cell29, strip287Cell31, strip287Cell36, strip287Cell38, strip287Cell62, strip287Cell63]⟩,
    ⟨⟨(2299/6720), (115/336)⟩, [strip287Cell2, strip287Cell3, strip287Cell6, strip287Cell12, strip287Cell14, strip287Cell30, strip287Cell32, strip287Cell37, strip287Cell38, strip287Cell62, strip287Cell63]⟩,
    ⟨⟨(115/336), (4601/13440)⟩, [strip287Cell2, strip287Cell4, strip287Cell15, strip287Cell17, strip287Cell19, strip287Cell39, strip287Cell41, strip287Cell53, strip287Cell56, strip287Cell62, strip287Cell63]⟩,
    ⟨⟨(4601/13440), (767/2240)⟩, [strip287Cell2, strip287Cell4, strip287Cell15, strip287Cell17, strip287Cell19, strip287Cell39, strip287Cell42, strip287Cell53, strip287Cell56, strip287Cell62, strip287Cell63]⟩,
    ⟨⟨(767/2240), (4603/13440)⟩, [strip287Cell2, strip287Cell4, strip287Cell15, strip287Cell18, strip287Cell20, strip287Cell40, strip287Cell43, strip287Cell54, strip287Cell56, strip287Cell62, strip287Cell63]⟩,
    ⟨⟨(4603/13440), (1151/3360)⟩, [strip287Cell2, strip287Cell4, strip287Cell15, strip287Cell18, strip287Cell20, strip287Cell40, strip287Cell44, strip287Cell55, strip287Cell56, strip287Cell62, strip287Cell63]⟩,
    ⟨⟨(1151/3360), (307/896)⟩, [strip287Cell2, strip287Cell4, strip287Cell16, strip287Cell21, strip287Cell23, strip287Cell45, strip287Cell49, strip287Cell57, strip287Cell61, strip287Cell62, strip287Cell63]⟩,
    ⟨⟨(307/896), (329/960)⟩, [strip287Cell2, strip287Cell4, strip287Cell16, strip287Cell21, strip287Cell23, strip287Cell46, strip287Cell50, strip287Cell58, strip287Cell61, strip287Cell62, strip287Cell63]⟩,
    ⟨⟨(329/960), (4607/13440)⟩, [strip287Cell2, strip287Cell4, strip287Cell16, strip287Cell22, strip287Cell24, strip287Cell47, strip287Cell51, strip287Cell59, strip287Cell61, strip287Cell62, strip287Cell63]⟩,
    ⟨⟨(4607/13440), (12/35)⟩, [strip287Cell2, strip287Cell4, strip287Cell16, strip287Cell22, strip287Cell24, strip287Cell48, strip287Cell52, strip287Cell60, strip287Cell61, strip287Cell62, strip287Cell63]⟩]⟩

theorem strip287Box1_checked : strip287Box1.check 15 = true := by decide +kernel

def strip287Box2 : CountCover :=
  ⟨⟨⟨(41/120), (12/35)⟩, ⟨(40081/100000), (11651/10000)⟩, (5259/50000), (92899/100000), (18809/50000), (11811/20000), (5259/50000), (213/2500), (101274598903/87500000000), ⟨(189707377/400000000), (481993903/1000000000)⟩, ⟨(7603661377537/40000000000000), (5615710963853/10000000000000)⟩⟩,
   [⟨⟨(41/120), (12/35)⟩, [strip287Cell64, strip287Cell65]⟩]⟩

theorem strip287Box2_checked : strip287Box2.check 15 = true := by decide +kernel

def strip287Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip287Box0, strip287Box0_checked⟩,
   ⟨strip287Box1, strip287Box1_checked⟩,
   ⟨strip287Box2, strip287Box2_checked⟩]

end Sharp.Step15.CountPlacement
