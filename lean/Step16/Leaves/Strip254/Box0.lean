module

public import Step16.CountPlacement.Strip254

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip254

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(67/64),
   [],
   [⟨4, (127/420), (17/56), 0, (11700669/312500000), (18391990271/10000000000), (-15000000000/32185982969), 3⟩],
   [⟨4, (127/420), (17/56), (1/8), (39896969/250000000), (18391990271/10000000000), (-12812500000/32185982969), 3⟩],
   (-674284443757553772486767178376095535769/548853213166779713510000000000000000000)⟩

theorem checked0 : input0.check 16 strip254Cell0 strip254Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(67/64),
   [],
   [⟨4, (127/420), (509/1680), (1/8), (847543557/5000000000), (18381800499/10000000000), (-9484375000/24126113151), 3⟩],
   [⟨4, (127/420), (509/1680), (3/16), (232019739/1000000000), (18381800499/10000000000), (-8664062500/24126113151), 3⟩],
   (-15718908077855226562500/13809324927271313864689)⟩

theorem checked1 : input1.check 16 strip254Cell1 strip254Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(67/64),
   [],
   [⟨4, (509/1680), (17/56), (1/8), (1702231493/10000000000), (18391990271/10000000000), (-12812500000/32185982969), 3⟩],
   [⟨4, (509/1680), (17/56), (3/16), (2327305173/10000000000), (18391990271/10000000000), (-11718750000/32185982969), 3⟩],
   (-1011605140795843750000/879143049965639766899)⟩

theorem checked2 : input2.check 16 strip254Cell2 strip254Box0.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(13/16),
   [(5/4)],
   [⟨5, (127/420), (509/1680), (-13/16), (-310785061/400000000), (18381800499/10000000000), (-8664062500/24126113151), 3⟩],
   [⟨5, (127/420), (509/1680), (-3/4), (-3580667579/5000000000), (18381800499/10000000000), (-7843750000/24126113151), 2⟩],
   (-14406019057706554687500/13809324927271313864689)⟩

theorem checked3 : input3.check 16 strip254Cell3 strip254Box0.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(13/16),
   [(5/4)],
   [⟨5, (509/1680), (17/56), (-13/16), (-7769094337/10000000000), (18391990271/10000000000), (-11718750000/32185982969), 3⟩],
   [⟨5, (509/1680), (17/56), (-3/4), (-716245303/1000000000), (18391990271/10000000000), (-10625000000/32185982969), 3⟩],
   (-928722631783656250000/879143049965639766899)⟩

theorem checked4 : input4.check 16 strip254Cell4 strip254Box0.domain := by decide +kernel

def input5 : CountLeafInput :=
  ⟨(13/16),
   [1],
   [⟨5, (127/420), (17/56), (-3/4), (-1451909137/2000000000), (18391990271/10000000000), (-10625000000/32185982969), 2⟩],
   [⟨5, (127/420), (17/56), (-1/2), (-2384968983/5000000000), (18391990271/10000000000), (-6250000000/32185982969), 2⟩],
   (-648821997254597958987867/1021122257054473885600000)⟩

theorem checked5 : input5.check 16 strip254Cell5 strip254Box0.domain := by decide +kernel

def input6 : CountLeafInput :=
  ⟨(13/16),
   [],
   [⟨5, (2427494667841107/8000000000000000), (17/56), (-1/2), (-4599725129/10000000000), (18391990271/10000000000), (-6250000000/32185982969), 2⟩],
   [⟨5, (2427494667841107/8000000000000000), (17/56), 0, (132190953/2500000000), (18391990271/10000000000), (1220703125000000000/15715812000003928953), 2⟩],
   (-1983203225723964344627173992643789941780206478911/3007457342266886011034472376711357244567357925000)⟩

theorem checked6 : input6.check 16 strip254Cell6 strip254Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip254Box0.domain 16)
  | 0 => some ⟨strip254Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip254Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip254Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip254Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip254Cell4, input4.certify checked4⟩
  | 5 => some ⟨strip254Cell5, input5.certify checked5⟩
  | 6 => some ⟨strip254Cell6, input6.certify checked6⟩
  | _ => none

theorem covers0 : strip254Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip254
