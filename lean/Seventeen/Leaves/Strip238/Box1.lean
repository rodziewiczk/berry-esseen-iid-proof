module

public import Seventeen.CountPlacement.Strip238

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip238

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input4 : CountLeafInput :=
  ⟨(51/64),
   [(5/4)],
   [⟨5, (17/60), (239/840), (-3/4), (-3587712341/5000000000), (3720586079/2000000000), (-2465000000000000000000/7813230764411696234919), 2⟩],
   [⟨5, (17/60), (239/840), (-1/2), (-2335437613/5000000000), (3720586079/2000000000), (-1415000000000000000000/7813230764411696234919), 2⟩],
   (-212367228045747156366310238693055536709/343286973495281263575625000000000000000)⟩

theorem checked4 : input4.check 17 strip238Cell4 strip238Box1.domain := by decide +kernel

def input5 : CountLeafInput :=
  ⟨(51/64),
   [1],
   [⟨5, (17/60), (239/840), (-1/2), (-2335437613/5000000000), (3720586079/2000000000), (-1415000000000000000000/7813230764411696234919), 2⟩],
   [⟨5, (17/60), (239/840), (-1/4), (-84188649/400000000), (3720586079/2000000000), (-365000000000000000000/7813230764411696234919), 2⟩],
   (-71678971023750000000/549259157592450021721)⟩

theorem checked5 : input5.check 17 strip238Cell5 strip238Box1.domain := by decide +kernel

def input6 : CountLeafInput :=
  ⟨(51/64),
   [],
   [⟨5, (17/60), (239/840), (-1/4), (-84188649/400000000), (3720586079/2000000000), (-365000000000000000000/7813230764411696234919), 2⟩],
   [⟨5, (17/60), (239/840), 0, (95419051/2000000000), (3720586079/2000000000), (17125000000000000000000/195330769153632389612139), 2⟩],
   (36626813814987369/104240799197500000)⟩

theorem checked6 : input6.check 17 strip238Cell6 strip238Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip238Box1.domain 17)
  | 4 => some ⟨strip238Cell4, input4.certify checked4⟩
  | 5 => some ⟨strip238Cell5, input5.certify checked5⟩
  | 6 => some ⟨strip238Cell6, input6.certify checked6⟩
  | _ => none

theorem covers1 : strip238Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip238
