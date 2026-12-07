module

public import Step15.CountPlacement.Strip256

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip256

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input16 : CountLeafInput :=
  ⟨(3/4),
   [1],
   [⟨5, (32/105), (257/840), (-13/16), (-1973806889/2500000000), (17847080499/10000000000), (-9375000000000000000000/41643187821325875452227), 2⟩],
   [⟨5, (32/105), (257/840), (-3/4), (-3619429901/5000000000), (17847080499/10000000000), (-23750000000000000000000/124929563463977626356681), 2⟩],
   (-10338572439546616520347958269343500808457/17303903603807688160768000000000000000000)⟩

theorem checked16 : input16.check 15 strip256Cell16 strip256Box2.domain := by decide +kernel

def input17 : CountLeafInput :=
  ⟨(3/4),
   [1],
   [⟨5, (32/105), (257/840), (-3/4), (-3619429901/5000000000), (17847080499/10000000000), (-23750000000000000000000/124929563463977626356681), 2⟩],
   [⟨5, (32/105), (257/840), (-1/2), (-4577471379/10000000000), (17847080499/10000000000), (-6250000000000000000000/124929563463977626356681), 2⟩],
   (-18014984031884765625/135186746904747563756)⟩

theorem checked17 : input17.check 15 strip256Cell17 strip256Box2.domain := by decide +kernel

def input18 : CountLeafInput :=
  ⟨(3/4),
   [(7/4)],
   [⟨5, (32/105), (257/840), (-1/2), (-4577471379/10000000000), (17847080499/10000000000), (-6250000000000000000000/124929563463977626356681), 2⟩],
   [⟨5, (32/105), (257/840), 0, (747374103/10000000000), (17847080499/10000000000), (89843750000000000000/390404885909752395171), 3⟩],
   (216328360867976718501/573480541245440000000)⟩

theorem checked18 : input18.check 15 strip256Cell18 strip256Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip256Box2.domain 15)
  | 16 => some ⟨strip256Cell16, input16.certify checked16⟩
  | 17 => some ⟨strip256Cell17, input17.certify checked17⟩
  | 18 => some ⟨strip256Cell18, input18.certify checked18⟩
  | _ => none

theorem covers2 : strip256Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Step15.Leaves.Strip256
