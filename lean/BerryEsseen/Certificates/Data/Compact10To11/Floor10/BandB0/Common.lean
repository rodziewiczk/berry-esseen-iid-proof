module

public import BerryEsseen.Certificates.DirectPanel10To11Fast
public import BerryEsseen.Certificates.DirectPanel10To11Certs
public import BerryEsseen.Certificates.Data.Compact10To11.Floor10.Support
public import BerryEsseen.Certificates.Data.Compact10To11.N10.JobB0P37
public import BerryEsseen.Certificates.Data.Compact10To11.N10.JobB0P38
public import BerryEsseen.Certificates.Data.Compact10To11.N10.JobB0P39
public import BerryEsseen.Certificates.Data.Compact10To11.N10.JobB0P40
public import BerryEsseen.Certificates.Data.Compact10To11.N10.JobB0P41
public import BerryEsseen.Certificates.Data.Compact10To11.N10.JobB0P42
public import BerryEsseen.Certificates.Data.Compact10To11.N10.JobB0P43
public import BerryEsseen.Certificates.Data.Compact10To11.N10.JobB0P44
public import BerryEsseen.Certificates.Data.Compact10To11.N10.JobB0P45
public import BerryEsseen.Certificates.Data.Compact10To11.N10.JobB0P46
public import BerryEsseen.Certificates.Data.Compact10To11.N10.JobB0P47
public import BerryEsseen.Certificates.Data.Compact10To11.N10.JobB0P48
public import BerryEsseen.Certificates.Data.Compact10To11.N10.JobB0P49
public import BerryEsseen.Certificates.Data.Compact10To11.N10.JobB0P50
public import BerryEsseen.Certificates.Data.Compact10To11.N10.JobB0P51
public import BerryEsseen.Certificates.Data.Compact10To11.N10.JobB0P52
public import BerryEsseen.Certificates.Data.Compact10To11.N10.JobB0P53
public import BerryEsseen.Certificates.Data.Compact10To11.N10.JobB0P54

public section
noncomputable section

namespace BerryEsseen.Data.Compact10To11.Floor10

open MeasureTheory BerryEsseen BerryEsseen.FiniteAcq

@[expose] def negRaysB0 : List (SRat × Nat) := [
  (⟨false, 243, 1000⟩, 52),
  (⟨false, 24, 125⟩, 56),
  (⟨false, 17, 125⟩, 60),
  (⟨false, 73, 1000⟩, 64),
  (⟨false, 7, 1000⟩, 68),
  (⟨true, 59, 1000⟩, 72),
  (⟨true, 31, 250⟩, 76),
  (⟨true, 193, 1000⟩, 80),
  (⟨true, 133, 500⟩, 84),
  (⟨true, 69, 200⟩, 88),
  (⟨true, 401, 1000⟩, 92)
]

@[expose] def posRaysB0 : List (SRat × Nat) := [
  (⟨true, 201, 1000⟩, 52),
  (⟨true, 79, 500⟩, 56),
  (⟨true, 11, 100⟩, 60),
  (⟨true, 57, 1000⟩, 64),
  (⟨true, 3, 1000⟩, 68),
  (⟨false, 1, 20⟩, 72),
  (⟨false, 103, 1000⟩, 76),
  (⟨false, 159, 1000⟩, 80),
  (⟨false, 11, 50⟩, 84),
  (⟨false, 143, 500⟩, 88),
  (⟨false, 357, 1000⟩, 92)
]

@[expose] def cfgB0 : DirectBandConfig1011 := {
  n := 10, K := ⟨0, 1⟩, rFb := ⟨23, 10⟩,
  cap := ⟨1047, 2500⟩, hcap := ⟨69, 200⟩,
  cRay := BerryEsseen.Data.Compact10To11.Floor10.cRay, S := BerryEsseen.Data.Compact10To11.Floor10.S_scale, e := BerryEsseen.Data.Compact10To11.Floor10.e_scale, q := BerryEsseen.Data.Compact10To11.Floor10.q_excess,
  root := rootBox1011_B0, negRays := negRaysB0, posRays := posRaysB0 }

theorem cfgB0_ok : checkDirectBandConfig1011 BerryEsseen.Data.Compact10To11.Floor10.suppTbl cfgB0 = true := by
  prawitz_kernel_rfl

@[expose] def verifiedSpecsB0 : List FiniteCountSpec := [
  BerryEsseen.Data.Compact10To11.N10.spec_b0_p37,
  BerryEsseen.Data.Compact10To11.N10.spec_b0_p38,
  BerryEsseen.Data.Compact10To11.N10.spec_b0_p39,
  BerryEsseen.Data.Compact10To11.N10.spec_b0_p40,
  BerryEsseen.Data.Compact10To11.N10.spec_b0_p41,
  BerryEsseen.Data.Compact10To11.N10.spec_b0_p42,
  BerryEsseen.Data.Compact10To11.N10.spec_b0_p43,
  BerryEsseen.Data.Compact10To11.N10.spec_b0_p44,
  BerryEsseen.Data.Compact10To11.N10.spec_b0_p45,
  BerryEsseen.Data.Compact10To11.N10.spec_b0_p46,
  BerryEsseen.Data.Compact10To11.N10.spec_b0_p47,
  BerryEsseen.Data.Compact10To11.N10.spec_b0_p48,
  BerryEsseen.Data.Compact10To11.N10.spec_b0_p49,
  BerryEsseen.Data.Compact10To11.N10.spec_b0_p50,
  BerryEsseen.Data.Compact10To11.N10.spec_b0_p51,
  BerryEsseen.Data.Compact10To11.N10.spec_b0_p52,
  BerryEsseen.Data.Compact10To11.N10.spec_b0_p53,
  BerryEsseen.Data.Compact10To11.N10.spec_b0_p54
]

namespace PanelParametersB0

@[expose] def hc_B0 : SInt := ⟨false, 397757919089362207⟩
@[expose] def ki_B0 : DInterval := ⟨⟨false, 0⟩, ⟨false, 0⟩⟩
@[expose] def rfb_B0 : DInterval := ⟨⟨false, 2651719460595748044⟩, ⟨false, 2651719460595748045⟩⟩
@[expose] def c0_B0 : SInt := ⟨false, 472351940437425206⟩
@[expose] def cap_B0 : SInt := ⟨false, 482843526129347514⟩

end PanelParametersB0

end BerryEsseen.Data.Compact10To11.Floor10

end
