module

public import Step16.Cover.Strip312

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip312Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(13/35), (313/840)⟩, ⟨0, (1/4)⟩, strip312From0.certified 0 (by decide +kernel)⟩

def strip312Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(13/35), (313/840)⟩, ⟨(1/4), (1/2)⟩, strip312From0.certified 1 (by decide +kernel)⟩

def strip312Cell2 : CountRectangle :=
  ⟨2, 6, ⟨(13/35), (313/840)⟩, ⟨(-1/2), 0⟩, strip312From0.certified 2 (by decide +kernel)⟩

def strip312Cell3 : CountRectangle :=
  ⟨3, 6, ⟨(13/35), (313/840)⟩, ⟨0, (1/2)⟩, strip312From0.certified 3 (by decide +kernel)⟩

def strip312Cell4 : CountRectangle :=
  ⟨4, 6, ⟨(13/35), (313/840)⟩, ⟨0, (1/2)⟩, strip312From0.certified 4 (by decide +kernel)⟩

def strip312Box0 : CountCover :=
  ⟨⟨⟨(13/35), (313/840)⟩, ⟨(-37059/25000), (7523/20000)⟩, (5851/50000), (11527/12500), (7513/20000), (13741/25000), (5851/50000), (10467/100000), (9250419044291/8400000000000), ⟨(4831867007/10000000000), (1227517421/2500000000)⟩, ⟨(-45490568104839/62500000000000), (9234613558183/50000000000000)⟩⟩,
   [⟨⟨(13/35), (313/840)⟩, [strip312Cell0, strip312Cell1, strip312Cell2, strip312Cell3]⟩]⟩

theorem strip312Box0_checked : strip312Box0.check 16 = true := by decide +kernel

def strip312Box1 : CountCover :=
  ⟨⟨⟨(13/35), (313/840)⟩, ⟨(18807/50000), (51701/50000)⟩, (3937/50000), (94799/100000), (6917/20000), (51947/100000), (3937/50000), (7097/100000), (9250419044291/8400000000000), ⟨(4831867007/10000000000), (4885645741/10000000000)⟩, ⟨(90872922800649/500000000000000), (252592770455441/500000000000000)⟩⟩,
   [⟨⟨(13/35), (313/840)⟩, [strip312Cell4]⟩]⟩

theorem strip312Box1_checked : strip312Box1.check 16 = true := by decide +kernel

def strip312Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip312Box0, strip312Box0_checked⟩,
   ⟨strip312Box1, strip312Box1_checked⟩]

end Sharp.Step16.CountPlacement
