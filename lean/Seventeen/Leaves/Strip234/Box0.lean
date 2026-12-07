module

public import Seventeen.CountPlacement.Strip234

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip234

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(65/64),
   [],
   [⟨4, (39/140), (47/168), (-1/2), (-1036854119/2500000000), (18507885033/10000000000), (-32968750000000000000000/48583198205347936838631), 4⟩],
   [⟨4, (39/140), (47/168), 0, (7706273/200000000), (18507885033/10000000000), (-19843750000000000000000/48583198205347936838631), 3⟩],
   (-131838847059241876460191554779307615951/95914308350534215530950000000000000000)⟩

theorem checked0 : input0.check 17 strip234Cell0 strip234Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(65/64),
   [],
   [⟨4, (39/140), (47/168), 0, (7706273/200000000), (18507885033/10000000000), (-19843750000000000000000/48583198205347936838631), 3⟩],
   [⟨4, (39/140), (47/168), (1/8), (803657311/5000000000), (18507885033/10000000000), (-16562500000000000000000/48583198205347936838631), 2⟩],
   (-2197693499167687500000/1918286167010684310619)⟩

theorem checked1 : input1.check 17 strip234Cell1 strip234Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(65/64),
   [],
   [⟨4, (39/140), (47/168), (1/8), (803657311/5000000000), (18507885033/10000000000), (-16562500000000000000000/48583198205347936838631), 2⟩],
   [⟨4, (39/140), (47/168), (3/16), (69665589/312500000), (18507885033/10000000000), (-14921875000000000000000/48583198205347936838631), 3⟩],
   (-2027404137926125000000/1918286167010684310619)⟩

theorem checked2 : input2.check 17 strip234Cell2 strip234Box0.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(25/32),
   [1],
   [⟨5, (39/140), (47/168), (-13/16), (-777949523/1000000000), (18507885033/10000000000), (-14921875000000000000000/48583198205347936838631), 3⟩],
   [⟨5, (39/140), (47/168), (-3/4), (-3576753017/5000000000), (18507885033/10000000000), (-13281250000000000000000/48583198205347936838631), 2⟩],
   (-1817192445711125000000/1918286167010684310619)⟩

theorem checked3 : input3.check 17 strip234Cell3 strip234Box0.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(25/32),
   [1],
   [⟨5, (39/140), (47/168), (-3/4), (-3576753017/5000000000), (18507885033/10000000000), (-13281250000000000000000/48583198205347936838631), 2⟩],
   [⟨5, (39/140), (47/168), (-1/2), (-183932431/400000000), (18507885033/10000000000), (-6718750000000000000000/48583198205347936838631), 2⟩],
   (-131991482309765925439771073/191828616701068431061900000)⟩

theorem checked4 : input4.check 17 strip234Cell4 strip234Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip234Box0.domain 17)
  | 0 => some ⟨strip234Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip234Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip234Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip234Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip234Cell4, input4.certify checked4⟩
  | _ => none

theorem covers0 : strip234Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip234
