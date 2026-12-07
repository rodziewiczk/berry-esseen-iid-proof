module

public import Step15.Cover.Strip404

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip404Cell0 : CountRectangle :=
  ⟨0, 7, ⟨(101/210), (27/56)⟩, ⟨(-1/2), 0⟩, strip404From0.certified 0 (by decide +kernel)⟩

def strip404Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(101/210), (27/56)⟩, ⟨0, (1/2)⟩, strip404From0.certified 1 (by decide +kernel)⟩

def strip404Cell2 : CountRectangle :=
  ⟨2, 8, ⟨(1804803135140603/3750000000000000), (27/56)⟩, ⟨(-1/2), 0⟩, strip404From0.certified 2 (by decide +kernel)⟩

def strip404Box0 : CountCover :=
  ⟨⟨⟨(101/210), (27/56)⟩, ⟨(-31021/50000), (14033/25000)⟩, (819/100000), (99337/100000), (15121/50000), (27891/100000), (189/25000), (819/100000), (280536113269/280000000000), ⟨(1249092641/2500000000), (5002270709/10000000000)⟩, ⟨(-155175439663889/500000000000000), (70196864859397/250000000000000)⟩⟩,
   [⟨⟨(101/210), (1804803135140603/3750000000000000)⟩, [strip404Cell0, strip404Cell1]⟩,
    ⟨⟨(1804803135140603/3750000000000000), (27/56)⟩, [strip404Cell0, strip404Cell1, strip404Cell2]⟩]⟩

theorem strip404Box0_checked : strip404Box0.check 15 = true := by decide +kernel

def strip404Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip404Box0, strip404Box0_checked⟩]

end Sharp.Step15.CountPlacement
