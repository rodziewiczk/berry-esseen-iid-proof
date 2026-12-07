module

public import Step15.CountPlacement.Strip259

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip259

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input32 : CountLeafInput :=
  ⟨(3/4),
   [],
   [⟨5, (37/120), (36163751621293/117187500000000), (-7/32), (-1501954219/10000000000), (17889872463/10000000000), (5948820018535000000/69882314313673781919), 2⟩],
   [⟨5, (37/120), (36163751621293/117187500000000), (-3/16), (-234224343/2000000000), (17889872463/10000000000), (796613682615000000/7764701590408197991), 2⟩],
   (2692912500000/7091016287857)⟩

theorem checked32 : input32.check 15 strip259Cell32 strip259Box6.domain := by decide +kernel

def input33 : CountLeafInput :=
  ⟨(3/4),
   [],
   [⟨5, (37/120), (13/42), (-3/16), (-333142143/2500000000), (8952349291/5000000000), (74218750000000000000/783330562940595403797), 2⟩],
   [⟨5, (37/120), (13/42), (-1/8), (-672724343/10000000000), (8952349291/5000000000), (101562500000000000000/783330562940595403797), 2⟩],
   (3590550000000/7091016287857)⟩

theorem checked33 : input33.check 15 strip259Cell33 strip259Box6.domain := by decide +kernel

def input34 : CountLeafInput :=
  ⟨(3/4),
   [],
   [⟨5, (37/120), (13/42), (-1/8), (-672724343/10000000000), (8952349291/5000000000), (101562500000000000000/783330562940595403797), 2⟩],
   [⟨5, (37/120), (13/42), 0, (635943923/10000000000), (8952349291/5000000000), (156250000000000000000/783330562940595403797), 3⟩],
   (5385825000000/7091016287857)⟩

theorem checked34 : input34.check 15 strip259Cell34 strip259Box6.domain := by decide +kernel

def input35 : CountLeafInput :=
  ⟨(3/4),
   [],
   [⟨5, (37/120), (13/42), 0, (635943923/10000000000), (8952349291/5000000000), (156250000000000000000/783330562940595403797), 3⟩],
   [⟨5, (37/120), (13/42), (1/4), (319039257/1000000000), (8952349291/5000000000), (265625000000000000000/783330562940595403797), 3⟩],
   (8976375000000/7091016287857)⟩

theorem checked35 : input35.check 15 strip259Cell35 strip259Box6.domain := by decide +kernel

def input36 : CountLeafInput :=
  ⟨(37/64),
   [(3/2)],
   [⟨6, (37/120), (13/42), (-3/4), (-1139425901/2000000000), (8952349291/5000000000), (265625000000000000000/783330562940595403797), 3⟩],
   [⟨6, (37/120), (13/42), (-1/2), (-2411020533/10000000000), (8952349291/5000000000), (125000000000000000000/261110187646865134599), 4⟩],
   (16537840535343339/10809476048562500)⟩

theorem checked36 : input36.check 15 strip259Cell36 strip259Box6.domain := by decide +kernel

def lookup6 : ℕ → Option (CertifiedRectangle strip259Box6.domain 15)
  | 32 => some ⟨strip259Cell32, input32.certify checked32⟩
  | 33 => some ⟨strip259Cell33, input33.certify checked33⟩
  | 34 => some ⟨strip259Cell34, input34.certify checked34⟩
  | 35 => some ⟨strip259Cell35, input35.certify checked35⟩
  | 36 => some ⟨strip259Cell36, input36.certify checked36⟩
  | _ => none

theorem covers6 : strip259Box6.checkLeaves lookup6 := by decide +kernel

end Sharp.Step15.Leaves.Strip259
