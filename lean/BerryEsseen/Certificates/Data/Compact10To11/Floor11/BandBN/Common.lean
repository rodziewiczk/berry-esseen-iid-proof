module

public import BerryEsseen.Certificates.DirectPanel10To11Fast
public import BerryEsseen.Certificates.DirectPanel10To11Certs
public import BerryEsseen.Certificates.Data.Compact10To11.Floor11.Support
public import BerryEsseen.Certificates.Data.Compact10To11.N11.JobBNP34
public import BerryEsseen.Certificates.Data.Compact10To11.N11.JobBNP35
public import BerryEsseen.Certificates.Data.Compact10To11.N11.JobBNP36
public import BerryEsseen.Certificates.Data.Compact10To11.N11.JobBNP37
public import BerryEsseen.Certificates.Data.Compact10To11.N11.JobBNP38
public import BerryEsseen.Certificates.Data.Compact10To11.N11.JobBNP39Q0
public import BerryEsseen.Certificates.Data.Compact10To11.N11.JobBNP39Q1
public import BerryEsseen.Certificates.Data.Compact10To11.N11.JobBNP39Q2
public import BerryEsseen.Certificates.Data.Compact10To11.N11.JobBNP39Q3
public import BerryEsseen.Certificates.Data.Compact10To11.N11.JobBNP40Q0
public import BerryEsseen.Certificates.Data.Compact10To11.N11.JobBNP40Q1
public import BerryEsseen.Certificates.Data.Compact10To11.N11.JobBNP40Q2
public import BerryEsseen.Certificates.Data.Compact10To11.N11.JobBNP40Q3
public import BerryEsseen.Certificates.Data.Compact10To11.N11.JobBNP41Q0
public import BerryEsseen.Certificates.Data.Compact10To11.N11.JobBNP41Q1
public import BerryEsseen.Certificates.Data.Compact10To11.N11.JobBNP41Q2
public import BerryEsseen.Certificates.Data.Compact10To11.N11.JobBNP41Q3
public import BerryEsseen.Certificates.Data.Compact10To11.N11.JobBNP42Q0
public import BerryEsseen.Certificates.Data.Compact10To11.N11.JobBNP42Q1
public import BerryEsseen.Certificates.Data.Compact10To11.N11.JobBNP42Q2
public import BerryEsseen.Certificates.Data.Compact10To11.N11.JobBNP42Q3
public import BerryEsseen.Certificates.Data.Compact10To11.N11.JobBNP43
public import BerryEsseen.Certificates.Data.Compact10To11.N11.JobBNP44
public import BerryEsseen.Certificates.Data.Compact10To11.N11.JobBNP45
public import BerryEsseen.Certificates.Data.Compact10To11.N11.JobBNP46
public import BerryEsseen.Certificates.Data.Compact10To11.N11.JobBNP47
public import BerryEsseen.Certificates.Data.Compact10To11.N11.JobBNP48
public import BerryEsseen.Certificates.Data.Compact10To11.N11.JobBNP49
public import BerryEsseen.Certificates.Data.Compact10To11.N11.JobBNP50
public import BerryEsseen.Certificates.Data.Compact10To11.N11.JobBNP51
public import BerryEsseen.Certificates.Data.Compact10To11.N11.JobBNP52
public import BerryEsseen.Certificates.Data.Compact10To11.N11.JobBNP53

public section
noncomputable section

namespace BerryEsseen.Data.Compact10To11.Floor11

open MeasureTheory BerryEsseen BerryEsseen.FiniteAcq

@[expose] def negRaysBN : List (SRat × Nat) := [
  (⟨false, 137, 500⟩, 52),
  (⟨false, 113, 500⟩, 56),
  (⟨false, 43, 250⟩, 60),
  (⟨false, 14, 125⟩, 64),
  (⟨false, 6, 125⟩, 68),
  (⟨true, 3, 200⟩, 72),
  (⟨true, 39, 500⟩, 76),
  (⟨true, 18, 125⟩, 80),
  (⟨true, 107, 500⟩, 84),
  (⟨true, 29, 100⟩, 88),
  (⟨true, 373, 1000⟩, 92)
]

@[expose] def posRaysBN : List (SRat × Nat) := [
  (⟨true, 51, 200⟩, 52),
  (⟨true, 193, 1000⟩, 56),
  (⟨true, 147, 1000⟩, 60),
  (⟨true, 12, 125⟩, 64),
  (⟨true, 11, 250⟩, 68),
  (⟨false, 3, 500⟩, 72),
  (⟨false, 57, 1000⟩, 76),
  (⟨false, 11, 100⟩, 80),
  (⟨false, 21, 125⟩, 84),
  (⟨false, 29, 125⟩, 88),
  (⟨false, 301, 1000⟩, 92)
]

@[expose] def cfgBN : DirectBandConfig1011 := {
  n := 11, K := ⟨0, 1⟩, rFb := ⟨12, 5⟩,
  cap := ⟨519, 1250⟩, hcap := ⟨93, 250⟩,
  cRay := BerryEsseen.Data.Compact10To11.Floor11.cRay, S := BerryEsseen.Data.Compact10To11.Floor11.S_scale, e := BerryEsseen.Data.Compact10To11.Floor11.e_scale, q := BerryEsseen.Data.Compact10To11.Floor11.q_excess,
  root := rootBox1011_BN, negRays := negRaysBN, posRays := posRaysBN }

theorem cfgBN_ok : checkDirectBandConfig1011 BerryEsseen.Data.Compact10To11.Floor11.suppTbl cfgBN = true := by
  prawitz_kernel_rfl

@[expose] def verifiedSpecsBN : List FiniteCountSpec := [
  BerryEsseen.Data.Compact10To11.N11.spec_bn_p34,
  BerryEsseen.Data.Compact10To11.N11.spec_bn_p35,
  BerryEsseen.Data.Compact10To11.N11.spec_bn_p36,
  BerryEsseen.Data.Compact10To11.N11.spec_bn_p37,
  BerryEsseen.Data.Compact10To11.N11.spec_bn_p38,
  BerryEsseen.Data.Compact10To11.N11.spec_bn_p39_q0,
  BerryEsseen.Data.Compact10To11.N11.spec_bn_p39_q1,
  BerryEsseen.Data.Compact10To11.N11.spec_bn_p39_q2,
  BerryEsseen.Data.Compact10To11.N11.spec_bn_p39_q3,
  BerryEsseen.Data.Compact10To11.N11.spec_bn_p40_q0,
  BerryEsseen.Data.Compact10To11.N11.spec_bn_p40_q1,
  BerryEsseen.Data.Compact10To11.N11.spec_bn_p40_q2,
  BerryEsseen.Data.Compact10To11.N11.spec_bn_p40_q3,
  BerryEsseen.Data.Compact10To11.N11.spec_bn_p41_q0,
  BerryEsseen.Data.Compact10To11.N11.spec_bn_p41_q1,
  BerryEsseen.Data.Compact10To11.N11.spec_bn_p41_q2,
  BerryEsseen.Data.Compact10To11.N11.spec_bn_p41_q3,
  BerryEsseen.Data.Compact10To11.N11.spec_bn_p42_q0,
  BerryEsseen.Data.Compact10To11.N11.spec_bn_p42_q1,
  BerryEsseen.Data.Compact10To11.N11.spec_bn_p42_q2,
  BerryEsseen.Data.Compact10To11.N11.spec_bn_p42_q3,
  BerryEsseen.Data.Compact10To11.N11.spec_bn_p43,
  BerryEsseen.Data.Compact10To11.N11.spec_bn_p44,
  BerryEsseen.Data.Compact10To11.N11.spec_bn_p45,
  BerryEsseen.Data.Compact10To11.N11.spec_bn_p46,
  BerryEsseen.Data.Compact10To11.N11.spec_bn_p47,
  BerryEsseen.Data.Compact10To11.N11.spec_bn_p48,
  BerryEsseen.Data.Compact10To11.N11.spec_bn_p49,
  BerryEsseen.Data.Compact10To11.N11.spec_bn_p50,
  BerryEsseen.Data.Compact10To11.N11.spec_bn_p51,
  BerryEsseen.Data.Compact10To11.N11.spec_bn_p52,
  BerryEsseen.Data.Compact10To11.N11.spec_bn_p53
]

namespace PanelParametersBN

@[expose] def hc_BN : SInt := ⟨false, 428886799713747076⟩
@[expose] def ki_BN : DInterval := ⟨⟨false, 0⟩, ⟨false, 0⟩⟩
@[expose] def rfb_BN : DInterval := ⟨⟨false, 2767011611056432742⟩, ⟨false, 2767011611056432743⟩⟩
@[expose] def c0_BN : SInt := ⟨false, 472351940437425206⟩
@[expose] def cap_BN : SInt := ⟨false, 478693008712762865⟩

end PanelParametersBN

end BerryEsseen.Data.Compact10To11.Floor11

end
