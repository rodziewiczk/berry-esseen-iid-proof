module

public import Step16.CountPlacement.Strip223

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip223

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input13 : CountLeafInput :=
  ⟨(43/64),
   [(3/2)],
   [⟨5, (223/840), (4/15), (-5/8), (-5272901263/10000000000), (17688665549/10000000000), (812500000000000000000/13266499164003316624791), 2⟩],
   [⟨5, (223/840), (4/15), (-1/2), (-764468767/2000000000), (17688665549/10000000000), (1750000000000000000000/13266499164003316624791), 2⟩],
   (177612540000000/303791598367063)⟩

theorem checked13 : input13.check 16 strip223Cell13 strip223Box3.domain := by decide +kernel

def input14 : CountLeafInput :=
  ⟨(43/64),
   [(3/2)],
   [⟨5, (223/840), (4/15), (-1/2), (-764468767/2000000000), (17688665549/10000000000), (1750000000000000000000/13266499164003316624791), 2⟩],
   [⟨5, (223/840), (4/15), (-1/4), (-242138373/2500000000), (17688665549/10000000000), (3625000000000000000000/13266499164003316624791), 3⟩],
   (353549490000000/303791598367063)⟩

theorem checked14 : input14.check 16 strip223Cell14 strip223Box3.domain := by decide +kernel

def input15 : CountLeafInput :=
  ⟨(43/64),
   [2],
   [⟨5, (223/840), (4/15), (-1/4), (-242138373/2500000000), (17688665549/10000000000), (3625000000000000000000/13266499164003316624791), 3⟩],
   [⟨5, (223/840), (4/15), 0, (884637009/5000000000), (17688665549/10000000000), (5500000000000000000000/13266499164003316624791), 3⟩],
   (10783837057179516561/6811470815405000000)⟩

theorem checked15 : input15.check 16 strip223Cell15 strip223Box3.domain := by decide +kernel

def lookup3 : ℕ → Option (CertifiedRectangle strip223Box3.domain 16)
  | 13 => some ⟨strip223Cell13, input13.certify checked13⟩
  | 14 => some ⟨strip223Cell14, input14.certify checked14⟩
  | 15 => some ⟨strip223Cell15, input15.certify checked15⟩
  | _ => none

theorem covers3 : strip223Box3.checkLeaves lookup3 := by decide +kernel

end Sharp.Step16.Leaves.Strip223
