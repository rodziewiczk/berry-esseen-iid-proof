module

public import Step16.CountPlacement.Strip227

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip227

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(29/32),
   [(3/2)],
   [⟨4, (227/840), (19/70), (-1/2), (-36071201/80000000), (17787865619/10000000000), (-3687500000/7782191207), 3⟩],
   [⟨4, (227/840), (19/70), (-3/8), (-3356846253/10000000000), (17787865619/10000000000), (-3140625000/7782191207), 3⟩],
   (-2735710052241162827595083201869742462819/2152035446078875679510000000000000000000)⟩

theorem checked0 : input0.check 16 strip227Cell0 strip227Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(29/32),
   [(3/2)],
   [⟨4, (227/840), (13/48), (-3/8), (-3258881667/10000000000), (17775607507/10000000000), (-1328125000/3332926407), 3⟩],
   [⟨4, (227/840), (13/48), (-5/16), (-2669170653/10000000000), (17775607507/10000000000), (-1210937500/3332926407), 3⟩],
   (-54625167219875625000/46026786410095889167)⟩

theorem checked1 : input1.check 16 strip227Cell1 strip227Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(29/32),
   [(3/2)],
   [⟨4, (13/48), (19/70), (-3/8), (-162938923/500000000), (17787865619/10000000000), (-3140625000/7782191207), 3⟩],
   [⟨4, (13/48), (19/70), (-5/16), (-2670023853/10000000000), (17787865619/10000000000), (-2867187500/7782191207), 3⟩],
   (-168827579505800000/140735765889700891)⟩

theorem checked2 : input2.check 16 strip227Cell2 strip227Box0.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(57/64),
   [],
   [⟨4, (227/840), (303/1120), (-5/16), (-1309847969/5000000000), (4442365829/2500000000), (-2804687500/7774140199), 3⟩],
   [⟨4, (227/840), (303/1120), (-9/32), (-2321734149/10000000000), (4442365829/2500000000), (-2667968750/7774140199), 2⟩],
   (-123092759954271953125/107292714868753394837)⟩

theorem checked3 : input3.check 16 strip227Cell3 strip227Box0.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(29/32),
   [(3/2)],
   [⟨4, (303/1120), (13/48), (-5/16), (-2620184521/10000000000), (17775607507/10000000000), (-1210937500/3332926407), 3⟩],
   [⟨4, (303/1120), (13/48), (-9/32), (-464489231/2000000000), (17775607507/10000000000), (-1152343750/3332926407), 2⟩],
   (-94494950535436250000/81882106507359971967)⟩

theorem checked4 : input4.check 16 strip227Cell4 strip227Box0.domain := by decide +kernel

def input5 : CountLeafInput :=
  ⟨(29/32),
   [],
   [⟨4, (227/840), (13/48), (-9/32), (-2371432287/10000000000), (17775607507/10000000000), (-1152343750/3332926407), 2⟩],
   [⟨4, (227/840), (13/48), (-1/4), (-2071878709/10000000000), (17775607507/10000000000), (-1093750000/3332926407), 2⟩],
   (-50311451549335781250/46026786410095889167)⟩

theorem checked5 : input5.check 16 strip227Cell5 strip227Box0.domain := by decide +kernel

def input6 : CountLeafInput :=
  ⟨(29/32),
   [(3/2)],
   [⟨4, (13/48), (911/3360), (-5/16), (-655154517/2500000000), (4445435401/2500000000), (-170781250/466770717), 3⟩],
   [⟨4, (13/48), (911/3360), (-9/32), (-2323102493/10000000000), (4445435401/2500000000), (-162578125/466770717), 3⟩],
   (-2937713501313450000/2530820807225675237)⟩

theorem checked6 : input6.check 16 strip227Cell6 strip227Box0.domain := by decide +kernel

def input7 : CountLeafInput :=
  ⟨(29/32),
   [(3/2)],
   [⟨4, (911/3360), (19/70), (-5/16), (-2620996721/10000000000), (17787865619/10000000000), (-2867187500/7782191207), 3⟩],
   [⟨4, (911/3360), (19/70), (-9/32), (-58092583/250000000), (17787865619/10000000000), (-2730468750/7782191207), 2⟩],
   (-4028267210505282500000/3450406399942773474239)⟩

theorem checked7 : input7.check 16 strip227Cell7 strip227Box0.domain := by decide +kernel

def input8 : CountLeafInput :=
  ⟨(29/32),
   [],
   [⟨4, (13/48), (19/70), (-9/32), (-2372730453/10000000000), (17787865619/10000000000), (-2730468750/7782191207), 2⟩],
   [⟨4, (13/48), (19/70), (-1/4), (-2073598921/10000000000), (17787865619/10000000000), (-2593750000/7782191207), 3⟩],
   (-22256394177950000/20105109412814413)⟩

theorem checked8 : input8.check 16 strip227Cell8 strip227Box0.domain := by decide +kernel

def input9 : CountLeafInput :=
  ⟨(29/32),
   [],
   [⟨4, (227/840), (19/70), (-1/4), (-1085833357/5000000000), (17787865619/10000000000), (-2593750000/7782191207), 3⟩],
   [⟨4, (227/840), (19/70), (-3/16), (-1568216909/10000000000), (17787865619/10000000000), (-2320312500/7782191207), 2⟩],
   (-210138576187295000000/215203544607887567951)⟩

theorem checked9 : input9.check 16 strip227Cell9 strip227Box0.domain := by decide +kernel

def input10 : CountLeafInput :=
  ⟨(29/32),
   [],
   [⟨4, (227/840), (19/70), (-3/16), (-1568216909/10000000000), (17787865619/10000000000), (-2320312500/7782191207), 2⟩],
   [⟨4, (227/840), (19/70), (-1/8), (-119801589/1250000000), (17787865619/10000000000), (-2046875000/7782191207), 2⟩],
   (-186625140291760625000/215203544607887567951)⟩

theorem checked10 : input10.check 16 strip227Cell10 strip227Box0.domain := by decide +kernel

def input11 : CountLeafInput :=
  ⟨(29/32),
   [],
   [⟨4, (227/840), (19/70), (-1/8), (-119801589/1250000000), (17787865619/10000000000), (-2046875000/7782191207), 2⟩],
   [⟨4, (227/840), (19/70), 0, (138454089/5000000000), (17787865619/10000000000), (-1500000000/7782191207), 2⟩],
   (-299680511879486425242847887/430407089215775135902000000)⟩

theorem checked11 : input11.check 16 strip227Cell11 strip227Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip227Box0.domain 16)
  | 0 => some ⟨strip227Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip227Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip227Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip227Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip227Cell4, input4.certify checked4⟩
  | 5 => some ⟨strip227Cell5, input5.certify checked5⟩
  | 6 => some ⟨strip227Cell6, input6.certify checked6⟩
  | 7 => some ⟨strip227Cell7, input7.certify checked7⟩
  | 8 => some ⟨strip227Cell8, input8.certify checked8⟩
  | 9 => some ⟨strip227Cell9, input9.certify checked9⟩
  | 10 => some ⟨strip227Cell10, input10.certify checked10⟩
  | 11 => some ⟨strip227Cell11, input11.certify checked11⟩
  | _ => none

theorem covers0 : strip227Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip227
