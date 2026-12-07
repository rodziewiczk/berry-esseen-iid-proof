module

public import Eighteen.CountPlacement.Strip223

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Eighteen.Leaves.Strip223

open Sharp.Eighteen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(51/64),
   [(5/4)],
   [⟨5, (223/840), (4/15), (-5/8), (-1457073431/2500000000), (58630197/31250000), (-4250000000000000000000/18761663038696225669053), 2⟩],
   [⟨5, (223/840), (4/15), (-1/2), (-4553965577/10000000000), (58630197/31250000), (-1000000000000000000000/6253887679565408556351), 2⟩],
   (-5607974489515981544571390728454741/9885754311374041132812500000000000)⟩

theorem checked0 : input0.check 18 strip223Cell0 strip223Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(51/64),
   [(5/4)],
   [⟨5, (223/840), (4/15), (-1/2), (-4553965577/10000000000), (58630197/31250000), (-1000000000000000000000/6253887679565408556351), 2⟩],
   [⟨5, (223/840), (4/15), (-3/8), (-3265993989/10000000000), (58630197/31250000), (-1750000000000000000000/18761663038696225669053), 2⟩],
   (-79577643625000000/253075310371175453)⟩

theorem checked1 : input1.check 18 strip223Cell1 strip223Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(51/64),
   [(3/2)],
   [⟨5, (223/840), (149/560), (-3/8), (-314578881/1000000000), (18748316251/10000000000), (-5750000000000000000000/65619106864081677576747), 2⟩],
   [⟨5, (223/840), (149/560), (-5/16), (-1248852867/5000000000), (18748316251/10000000000), (-1187500000000000000000/21873035621360559192249), 2⟩],
   (-250978970545200000000/1331158009566013184921)⟩

theorem checked2 : input2.check 18 strip223Cell2 strip223Box0.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(51/64),
   [(3/2)],
   [⟨5, (149/560), (4/15), (-3/8), (-3158485349/10000000000), (58630197/31250000), (-1750000000000000000000/18761663038696225669053), 2⟩],
   [⟨5, (149/560), (4/15), (-5/16), (-502312041/2000000000), (58630197/31250000), (-125000000000000000000/2084629226521802852117), 2⟩],
   (-3738359375000000/17785066570473069)⟩

theorem checked3 : input3.check 18 strip223Cell3 strip223Box0.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(51/64),
   [],
   [⟨5, (223/840), (149/560), (-5/16), (-1248852867/5000000000), (18748316251/10000000000), (-1187500000000000000000/21873035621360559192249), 2⟩],
   [⟨5, (223/840), (149/560), (-1/4), (-924224387/5000000000), (18748316251/10000000000), (-125000000000000000000/5965373351280152506977), 2⟩],
   (-2133128190600000000/35977243501784140133)⟩

theorem checked4 : input4.check 18 strip223Cell4 strip223Box0.domain := by decide +kernel

def input5 : CountLeafInput :=
  ⟨(51/64),
   [],
   [⟨5, (149/560), (4/15), (-5/16), (-502312041/2000000000), (58630197/31250000), (-125000000000000000000/2084629226521802852117), 2⟩],
   [⟨5, (149/560), (4/15), (-1/4), (-465835411/2500000000), (58630197/31250000), (-500000000000000000000/18761663038696225669053), 2⟩],
   (-3053890468750000/37546251648776479)⟩

theorem checked5 : input5.check 18 strip223Cell5 strip223Box0.domain := by decide +kernel

def input6 : CountLeafInput :=
  ⟨(51/64),
   [],
   [⟨5, (223/840), (4/15), (-1/4), (-984998189/5000000000), (58630197/31250000), (-500000000000000000000/18761663038696225669053), 2⟩],
   [⟨5, (223/840), (4/15), 0, (124470309/2000000000), (58630197/31250000), (6250000000000000000/58630197009197776633), 2⟩],
   (249582630193141019103/759478995917657500000)⟩

theorem checked6 : input6.check 18 strip223Cell6 strip223Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip223Box0.domain 18)
  | 0 => some ⟨strip223Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip223Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip223Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip223Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip223Cell4, input4.certify checked4⟩
  | 5 => some ⟨strip223Cell5, input5.certify checked5⟩
  | 6 => some ⟨strip223Cell6, input6.certify checked6⟩
  | _ => none

theorem covers0 : strip223Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Eighteen.Leaves.Strip223
