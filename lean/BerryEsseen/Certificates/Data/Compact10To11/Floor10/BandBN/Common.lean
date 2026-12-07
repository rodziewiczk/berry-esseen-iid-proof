module

public import BerryEsseen.Certificates.DirectPanel10To11Fast
public import BerryEsseen.Certificates.DirectPanel10To11Certs
public import BerryEsseen.Certificates.Data.Compact10To11.Floor10.Support
public import BerryEsseen.Certificates.Data.Compact10To11.N10.JobBNP34
public import BerryEsseen.Certificates.Data.Compact10To11.N10.JobBNP35
public import BerryEsseen.Certificates.Data.Compact10To11.N10.JobBNP36
public import BerryEsseen.Certificates.Data.Compact10To11.N10.JobBNP37
public import BerryEsseen.Certificates.Data.Compact10To11.N10.JobBNP38
public import BerryEsseen.Certificates.Data.Compact10To11.N10.JobBNP39
public import BerryEsseen.Certificates.Data.Compact10To11.N10.JobBNP40
public import BerryEsseen.Certificates.Data.Compact10To11.N10.JobBNP41
public import BerryEsseen.Certificates.Data.Compact10To11.N10.JobBNP42Q0
public import BerryEsseen.Certificates.Data.Compact10To11.N10.JobBNP42Q1
public import BerryEsseen.Certificates.Data.Compact10To11.N10.JobBNP42Q2
public import BerryEsseen.Certificates.Data.Compact10To11.N10.JobBNP42Q3
public import BerryEsseen.Certificates.Data.Compact10To11.N10.JobBNP43
public import BerryEsseen.Certificates.Data.Compact10To11.N10.JobBNP44
public import BerryEsseen.Certificates.Data.Compact10To11.N10.JobBNP45
public import BerryEsseen.Certificates.Data.Compact10To11.N10.JobBNP46
public import BerryEsseen.Certificates.Data.Compact10To11.N10.JobBNP47
public import BerryEsseen.Certificates.Data.Compact10To11.N10.JobBNP48
public import BerryEsseen.Certificates.Data.Compact10To11.N10.JobBNP49
public import BerryEsseen.Certificates.Data.Compact10To11.N10.JobBNP50
public import BerryEsseen.Certificates.Data.Compact10To11.N10.JobBNP51
public import BerryEsseen.Certificates.Data.Compact10To11.N10.JobBNP52
public import BerryEsseen.Certificates.Data.Compact10To11.N10.JobBNP53

public section
noncomputable section

namespace BerryEsseen.Data.Compact10To11.Floor10

open MeasureTheory BerryEsseen BerryEsseen.FiniteAcq

@[expose] def negRaysBN : List (SRat × Nat) := [
  (⟨false, 69, 250⟩, 52),
  (⟨false, 57, 250⟩, 56),
  (⟨false, 87, 500⟩, 60),
  (⟨false, 113, 1000⟩, 64),
  (⟨false, 1, 20⟩, 68),
  (⟨true, 13, 1000⟩, 72),
  (⟨true, 19, 250⟩, 76),
  (⟨true, 71, 500⟩, 80),
  (⟨true, 213, 1000⟩, 84),
  (⟨true, 289, 1000⟩, 88),
  (⟨true, 93, 250⟩, 92)
]

@[expose] def posRaysBN : List (SRat × Nat) := [
  (⟨true, 257, 1000⟩, 52),
  (⟨true, 97, 500⟩, 56),
  (⟨true, 37, 250⟩, 60),
  (⟨true, 97, 1000⟩, 64),
  (⟨true, 23, 500⟩, 68),
  (⟨false, 1, 250⟩, 72),
  (⟨false, 11, 200⟩, 76),
  (⟨false, 109, 1000⟩, 80),
  (⟨false, 167, 1000⟩, 84),
  (⟨false, 23, 100⟩, 88),
  (⟨false, 299, 1000⟩, 92)
]

@[expose] def cfgBN : DirectBandConfig1011 := {
  n := 10, K := ⟨0, 1⟩, rFb := ⟨12, 5⟩,
  cap := ⟨519, 1250⟩, hcap := ⟨93, 250⟩,
  cRay := BerryEsseen.Data.Compact10To11.Floor10.cRay, S := BerryEsseen.Data.Compact10To11.Floor10.S_scale, e := BerryEsseen.Data.Compact10To11.Floor10.e_scale, q := BerryEsseen.Data.Compact10To11.Floor10.q_excess,
  root := rootBox1011_BN, negRays := negRaysBN, posRays := posRaysBN }

theorem cfgBN_ok : checkDirectBandConfig1011 BerryEsseen.Data.Compact10To11.Floor10.suppTbl cfgBN = true := by
  prawitz_kernel_rfl

@[expose] def verifiedSpecsBN : List FiniteCountSpec := [
  BerryEsseen.Data.Compact10To11.N10.spec_bn_p34,
  BerryEsseen.Data.Compact10To11.N10.spec_bn_p35,
  BerryEsseen.Data.Compact10To11.N10.spec_bn_p36,
  BerryEsseen.Data.Compact10To11.N10.spec_bn_p37,
  BerryEsseen.Data.Compact10To11.N10.spec_bn_p38,
  BerryEsseen.Data.Compact10To11.N10.spec_bn_p39,
  BerryEsseen.Data.Compact10To11.N10.spec_bn_p40,
  BerryEsseen.Data.Compact10To11.N10.spec_bn_p41,
  BerryEsseen.Data.Compact10To11.N10.spec_bn_p42_q0,
  BerryEsseen.Data.Compact10To11.N10.spec_bn_p42_q1,
  BerryEsseen.Data.Compact10To11.N10.spec_bn_p42_q2,
  BerryEsseen.Data.Compact10To11.N10.spec_bn_p42_q3,
  BerryEsseen.Data.Compact10To11.N10.spec_bn_p43,
  BerryEsseen.Data.Compact10To11.N10.spec_bn_p44,
  BerryEsseen.Data.Compact10To11.N10.spec_bn_p45,
  BerryEsseen.Data.Compact10To11.N10.spec_bn_p46,
  BerryEsseen.Data.Compact10To11.N10.spec_bn_p47,
  BerryEsseen.Data.Compact10To11.N10.spec_bn_p48,
  BerryEsseen.Data.Compact10To11.N10.spec_bn_p49,
  BerryEsseen.Data.Compact10To11.N10.spec_bn_p50,
  BerryEsseen.Data.Compact10To11.N10.spec_bn_p51,
  BerryEsseen.Data.Compact10To11.N10.spec_bn_p52,
  BerryEsseen.Data.Compact10To11.N10.spec_bn_p53
]

namespace PanelParametersBN

@[expose] def hc_BN : SInt := ⟨false, 428886799713747076⟩
@[expose] def ki_BN : DInterval := ⟨⟨false, 0⟩, ⟨false, 0⟩⟩
@[expose] def rfb_BN : DInterval := ⟨⟨false, 2767011611056432742⟩, ⟨false, 2767011611056432743⟩⟩
@[expose] def c0_BN : SInt := ⟨false, 472351940437425206⟩
@[expose] def cap_BN : SInt := ⟨false, 478693008712762865⟩

end PanelParametersBN

end BerryEsseen.Data.Compact10To11.Floor10

end
