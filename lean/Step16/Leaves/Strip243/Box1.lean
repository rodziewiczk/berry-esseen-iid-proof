module

public import Step16.CountPlacement.Strip243

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip243

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input5 : CountLeafInput :=
  ⟨(63/64),
   [],
   [⟨4, (81/280), (61/210), (-1/2), (-2168841993/5000000000), (18159285151/10000000000), (-60250000000/95336247027), 3⟩],
   [⟨4, (81/280), (61/210), 0, (259383433/10000000000), (18159285151/10000000000), (-2000000000/5608014531), 3⟩],
   (-6498737745305290013178511550227/5815991094013533746948242187500)⟩

theorem checked5 : input5.check 16 strip243Cell5 strip243Box1.domain := by decide +kernel

def input6 : CountLeafInput :=
  ⟨(63/64),
   [],
   [⟨4, (81/280), (61/210), 0, (259383433/10000000000), (18159285151/10000000000), (-2000000000/5608014531), 3⟩],
   [⟨4, (81/280), (61/210), (1/8), (1490728779/10000000000), (18159285151/10000000000), (-27437500000/95336247027), 2⟩],
   (-237692531826400000000/257280834827657889657)⟩

theorem checked6 : input6.check 16 strip243Cell6 strip243Box1.domain := by decide +kernel

def input7 : CountLeafInput :=
  ⟨(63/64),
   [],
   [⟨4, (81/280), (487/1680), (1/8), (79582389/500000000), (18148277531/10000000000), (-13468750000/47639228511), 2⟩],
   [⟨4, (81/280), (487/1680), (3/16), (2218128257/10000000000), (18148277531/10000000000), (-11828125000/47639228511), 2⟩],
   (-457433836552062500000/550368843862243512591)⟩

theorem checked7 : input7.check 16 strip243Cell7 strip243Box1.domain := by decide +kernel

def input8 : CountLeafInput :=
  ⟨(63/64),
   [],
   [⟨4, (487/1680), (61/210), (1/8), (1594099993/10000000000), (18159285151/10000000000), (-27437500000/95336247027), 2⟩],
   [⟨4, (487/1680), (61/210), (3/16), (1110247529/5000000000), (18159285151/10000000000), (-24156250000/95336247027), 2⟩],
   (-23545580316983550000000/27820184162917510696019)⟩

theorem checked8 : input8.check 16 strip243Cell8 strip243Box1.domain := by decide +kernel

def input9 : CountLeafInput :=
  ⟨(3/4),
   [(5/4)],
   [⟨5, (81/280), (487/1680), (-13/16), (-7729385169/10000000000), (18148277531/10000000000), (-11828125000/47639228511), 2⟩],
   [⟨5, (81/280), (487/1680), (-3/4), (-708257407/1000000000), (18148277531/10000000000), (-10187500000/47639228511), 2⟩],
   (-396359384717687500000/550368843862243512591)⟩

theorem checked9 : input9.check 16 strip243Cell9 strip243Box1.domain := by decide +kernel

def input10 : CountLeafInput :=
  ⟨(49/64),
   [(5/4)],
   [⟨5, (487/1680), (61/210), (-13/16), (-302091/390625), (18159285151/10000000000), (-24156250000/95336247027), 2⟩],
   [⟨5, (487/1680), (61/210), (-3/4), (-177214137/250000000), (18159285151/10000000000), (-20875000000/95336247027), 2⟩],
   (-20476954691572050000000/27820184162917510696019)⟩

theorem checked10 : input10.check 16 strip243Cell10 strip243Box1.domain := by decide +kernel

def input11 : CountLeafInput :=
  ⟨(49/64),
   [1],
   [⟨5, (81/280), (61/210), (-3/4), (-898538101/1250000000), (18159285151/10000000000), (-20875000000/95336247027), 2⟩],
   [⟨5, (81/280), (61/210), (-1/2), (-4564333587/10000000000), (18159285151/10000000000), (-7750000000/95336247027), 2⟩],
   (-43383296163813880513485169/64320208706914472414250000)⟩

theorem checked11 : input11.check 16 strip243Cell11 strip243Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip243Box1.domain 16)
  | 5 => some ⟨strip243Cell5, input5.certify checked5⟩
  | 6 => some ⟨strip243Cell6, input6.certify checked6⟩
  | 7 => some ⟨strip243Cell7, input7.certify checked7⟩
  | 8 => some ⟨strip243Cell8, input8.certify checked8⟩
  | 9 => some ⟨strip243Cell9, input9.certify checked9⟩
  | 10 => some ⟨strip243Cell10, input10.certify checked10⟩
  | 11 => some ⟨strip243Cell11, input11.certify checked11⟩
  | _ => none

theorem covers1 : strip243Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step16.Leaves.Strip243
