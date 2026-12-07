module

public import Step15.CountPlacement.Strip239

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip239

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(57/64),
   [(3/2)],
   [⟨4, (239/840), (2/7), (-3/4), (-6828396221/10000000000), (8748177653/5000000000), (-36250000000000000000000/61237243562439225831893), 3⟩],
   [⟨4, (239/840), (2/7), (-1/2), (-461352861/1000000000), (8748177653/5000000000), (-27500000000000000000000/61237243562439225831893), 3⟩],
   (-3005182493998993265238035561894977491/2263320784545014748728750000000000000)⟩

theorem checked0 : input0.check 15 strip239Cell0 strip239Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(57/64),
   [1],
   [⟨4, (239/840), (2/7), (-1/2), (-461352861/1000000000), (8748177653/5000000000), (-27500000000000000000000/61237243562439225831893), 3⟩],
   [⟨4, (239/840), (2/7), (-3/8), (-862188303/2500000000), (8748177653/5000000000), (-23125000000000000000000/61237243562439225831893), 3⟩],
   (-2028235145737500000000/1810656627636011798983)⟩

theorem checked1 : input1.check 15 strip239Cell1 strip239Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(57/64),
   [(3/2)],
   [⟨4, (239/840), (2/7), (-3/8), (-862188303/2500000000), (8748177653/5000000000), (-23125000000000000000000/61237243562439225831893), 3⟩],
   [⟨4, (239/840), (2/7), (-5/16), (-142704973/500000000), (8748177653/5000000000), (-20937500000000000000000/61237243562439225831893), 3⟩],
   (-1891350619183593750000/1810656627636011798983)⟩

theorem checked2 : input2.check 15 strip239Cell2 strip239Box0.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(57/64),
   [],
   [⟨4, (239/840), (2/7), (-5/16), (-142704973/500000000), (8748177653/5000000000), (-20937500000000000000000/61237243562439225831893), 3⟩],
   [⟨4, (239/840), (2/7), (-1/4), (-2252139131/10000000000), (8748177653/5000000000), (-18750000000000000000000/61237243562439225831893), 2⟩],
   (-1711084289553515625000/1810656627636011798983)⟩

theorem checked3 : input3.check 15 strip239Cell3 strip239Box0.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(57/64),
   [],
   [⟨4, (239/840), (2/7), (-1/4), (-2252139131/10000000000), (8748177653/5000000000), (-18750000000000000000000/61237243562439225831893), 2⟩],
   [⟨4, (239/840), (2/7), 0, (214324137/10000000000), (8748177653/5000000000), (-10000000000000000000000/61237243562439225831893), 2⟩],
   (-192341125144210121832459/289705060421761887837280)⟩

theorem checked4 : input4.check 15 strip239Cell4 strip239Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip239Box0.domain 15)
  | 0 => some ⟨strip239Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip239Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip239Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip239Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip239Cell4, input4.certify checked4⟩
  | _ => none

theorem covers0 : strip239Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step15.Leaves.Strip239
